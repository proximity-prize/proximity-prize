import ProximityPrize.SubmissionLower.FirstRated7040UpperLowBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle000
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle001
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle002
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle003
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle004
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCacheBundle005
import ProximityPrize.SubmissionLower.FirstRated7040UpperLowCore

section BundlePiece0

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R4H2

namespace p2
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 250, 11, 260108, 536010, 9766517922, 7271320518, 0⟩, ⟨1, 195, 8, 536011, 677822, 35950378059, 35302007187, 0⟩, ⟨2, 199, 8, 677823, 831704, 0, 0, 0⟩, ⟨1, 207, 8, 831705, 994054, 0, 0, 0⟩, ⟨2, 190, 5, 994055, 1333991, 0, 0, 0⟩, ⟨2, 216, 2, 1333992, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_41, tailRank_89_41)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_89_41, tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_89_41.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (523761, 89337094, 30189726, 18155662966)
  | 1 => (267300, 36271840, 12258620, 5865220900)
  | 2 => (267300, 36271840, 12258620, 5865220900)
  | _ => (523761, 89337094, 30189726, 18155662966)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 2) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_298_89_41.symm
  | 1, _ => groupStats_237_71_32.symm
  | 2, _ => groupStats_237_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 2 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 2 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 344370⟩
  | 3 => ⟨239, 75, 34, 3200000, 344511⟩
  | 4 => ⟨239, 75, 34, 3200000, 344530⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 197, 8, 391179, 658124, 36919955037, 36262324140, 0⟩, ⟨1, 198, 8, 658125, 796625, 0, 0, 0⟩, ⟨2, 205, 8, 796626, 949020, 0, 0, 0⟩, ⟨3, 207, 8, 949021, 1126400, 0, 0, 0⟩, ⟨4, 208, 7, 1126401, 1339042, 0, 0, 0⟩, ⟨1, 190, 2, 1339043, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (265980, 35959000, 12196624, 5791077820)
  | 1 => (265980, 35959000, 12196624, 5791077820)
  | 2 => (265980, 35959000, 12196624, 5791077820)
  | 3 => (265980, 35959000, 12196624, 5791077820)
  | 4 => (265980, 35959000, 12196624, 5791077820)
  | _ => (265980, 35959000, 12196624, 5791077820)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_236_71_32.symm
  | 1, _ => groupStats_236_71_32.symm
  | 2, _ => groupStats_236_71_32.symm
  | 3, _ => groupStats_236_71_32.symm
  | 4, _ => groupStats_236_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 3 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 68270⟩
  | 2 => ⟨239, 75, 34, 3200000, 102303⟩
  | 3 => ⟨239, 75, 34, 3200000, 102397⟩
  | 4 => ⟨239, 75, 34, 3200000, 344527⟩
  | 5 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 8, 522250, 803075, 1725618600, 779988420, 0⟩, ⟨1, 206, 8, 803076, 942099, 0, 0, 0⟩, ⟨2, 206, 8, 942100, 1094852, 0, 0, 0⟩, ⟨3, 202, 8, 1094853, 1277191, 0, 0, 0⟩, ⟨4, 214, 7, 1277192, 1491291, 0, 0, 0⟩, ⟨5, 192, 2, 1491292, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (264660, 35647480, 12134628, 5717559100)
  | 1 => (264660, 35647480, 12134628, 5717559100)
  | 2 => (264660, 35647480, 12134628, 5717559100)
  | 3 => (264660, 35647480, 12134628, 5717559100)
  | 4 => (264660, 35647480, 12134628, 5717559100)
  | 5 => (264660, 35647480, 12134628, 5717559100)
  | _ => (264660, 35647480, 12134628, 5717559100)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_235_71_32.symm
  | 1, _ => groupStats_235_71_32.symm
  | 2, _ => groupStats_235_71_32.symm
  | 3, _ => groupStats_235_71_32.symm
  | 4, _ => groupStats_235_71_32.symm
  | 5, _ => groupStats_235_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 344528⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 250, 9, 653321, 894960, 16363609944, 14617508664, 0⟩, ⟨1, 210, 7, 894961, 1034711, 40046545614, 39464185917, 0⟩, ⟨2, 211, 7, 1034712, 1185808, 0, 0, 0⟩, ⟨1, 217, 7, 1185809, 1354703, 0, 0, 0⟩, ⟨3, 217, 7, 1354704, 1570192, 0, 0, 0⟩, ⟨2, 168, 1, 1570193, 4434613, 403727819925, 403606242645, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_84_41, tailRank_84_41)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_84_41, tailRank_84_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_84_41.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (439824, 70307006, 23982350, 13382421514)
  | 1 => (263340, 35337280, 12072632, 5644662100)
  | 2 => (263340, 35337280, 12072632, 5644662100)
  | 3 => (263340, 35337280, 12072632, 5644662100)
  | _ => (439824, 70307006, 23982350, 13382421514)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_279_84_41.symm
  | 1, _ => groupStats_234_71_32.symm
  | 2, _ => groupStats_234_71_32.symm
  | 3, _ => groupStats_234_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2329⟩
  | 1 => ⟨239, 75, 34, 3200000, 2353⟩
  | 2 => ⟨239, 75, 34, 3200000, 345288⟩
  | 3 => ⟨239, 75, 34, 3200000, 345306⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨239, 75, 34, 3200000, 2329⟩
private def bonds : List AQInterval := [⟨0, 207, 7, 784392, 1096166, 36225775735, 35655848093, 0⟩, ⟨1, 218, 7, 1096167, 1335474, 0, 0, 0⟩, ⟨2, 168, 4, 1335475, 1650490, 116543406120, 116293177020, 0⟩, ⟨3, 156, 2, 1650491, 2888269, 231359706000, 231214284900, 0⟩, ⟨4, 173, 2, 2888270, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (262020, 35028400, 12010636, 5572384180)
  | 1 => (262020, 35028400, 12010636, 5572384180)
  | 2 => (262020, 35028400, 12010636, 5572384180)
  | 3 => (262020, 35028400, 12010636, 5572384180)
  | 4 => (262020, 35028400, 12010636, 5572384180)
  | _ => (262020, 35028400, 12010636, 5572384180)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_233_71_32.symm
  | 1, _ => groupStats_233_71_32.symm
  | 2, _ => groupStats_233_71_32.symm
  | 3, _ => groupStats_233_71_32.symm
  | 4, _ => groupStats_233_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2342⟩
  | 1 => ⟨239, 75, 34, 3200000, 2308⟩
  | 2 => ⟨239, 75, 34, 3200000, 2280⟩
  | 3 => ⟨239, 75, 34, 3200000, 345292⟩
  | 4 => ⟨239, 75, 34, 3200000, 2257⟩
  | _ => ⟨239, 75, 34, 3200000, 2342⟩
private def bonds : List AQInterval := [⟨0, 213, 7, 915463, 1208961, 1419385839, 857787654, 0⟩, ⟨1, 206, 6, 1208962, 1422949, 41774853439, 41314485887, 0⟩, ⟨2, 199, 5, 1422950, 1727665, 18767158425, 18430724745, 0⟩, ⟨3, 167, 3, 1727666, 2317492, 155855552385, 155658513345, 0⟩, ⟨4, 174, 2, 2317493, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (260700, 34720840, 11948640, 5500722700)
  | 1 => (260700, 34720840, 11948640, 5500722700)
  | 2 => (260700, 34720840, 11948640, 5500722700)
  | 3 => (260700, 34720840, 11948640, 5500722700)
  | 4 => (260700, 34720840, 11948640, 5500722700)
  | _ => (260700, 34720840, 11948640, 5500722700)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_232_71_32.symm
  | 1, _ => groupStats_232_71_32.symm
  | 2, _ => groupStats_232_71_32.symm
  | 3, _ => groupStats_232_71_32.symm
  | 4, _ => groupStats_232_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2346⟩
  | 1 => ⟨239, 75, 34, 3200000, 153369⟩
  | 2 => ⟨239, 75, 34, 3200000, 2285⟩
  | 3 => ⟨239, 75, 34, 3200000, 345237⟩
  | 4 => ⟨239, 75, 34, 3200000, 345666⟩
  | _ => ⟨300, 93, 43, 3200000, 2346⟩
private def bonds : List AQInterval := [⟨0, 270, 8, 1046534, 1297430, 108581031216, 106753752567, 0⟩, ⟨1, 202, 6, 1297431, 1502709, 0, 0, 0⟩, ⟨2, 201, 5, 1502710, 1795320, 0, 0, 0⟩, ⟨3, 180, 4, 1795321, 2270063, 53183406120, 52941037620, 0⟩, ⟨4, 138, 1, 2270064, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_41, tailRank_89_41)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_89_41, tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_89_41.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511413, 85688260, 29461152, 17077396504)
  | 1 => (259380, 34414600, 11886644, 5429675020)
  | 2 => (259380, 34414600, 11886644, 5429675020)
  | 3 => (259380, 34414600, 11886644, 5429675020)
  | 4 => (259380, 34414600, 11886644, 5429675020)
  | _ => (511413, 85688260, 29461152, 17077396504)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_292_89_41.symm
  | 1, _ => groupStats_231_71_32.symm
  | 2, _ => groupStats_231_71_32.symm
  | 3, _ => groupStats_231_71_32.symm
  | 4, _ => groupStats_231_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 2353⟩
  | 1 => ⟨239, 75, 34, 3200000, 6284⟩
  | 2 => ⟨239, 75, 34, 3200000, 2285⟩
  | 3 => ⟨239, 75, 34, 3200000, 345216⟩
  | 4 => ⟨239, 75, 34, 3200000, 345456⟩
  | _ => ⟨300, 93, 43, 3200000, 2353⟩
private def bonds : List AQInterval := [⟨0, 278, 8, 1177605, 1368568, 49310631216, 47490705801, 0⟩, ⟨1, 205, 6, 1368569, 1546541, 2686915140, 2255892240, 0⟩, ⟨2, 202, 5, 1546542, 1807506, 0, 0, 0⟩, ⟨3, 181, 4, 1807507, 2245026, 55487400240, 55242411540, 0⟩, ⟨4, 145, 1, 2245027, 4434613, 268847859615, 268758772815, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_89_41, tailRank_89_41)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_89_41, tailRank_89_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_89_41.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (509355, 85087324, 29339723, 16901923192)
  | 1 => (258060, 34109680, 11824648, 5359238500)
  | 2 => (258060, 34109680, 11824648, 5359238500)
  | 3 => (258060, 34109680, 11824648, 5359238500)
  | 4 => (258060, 34109680, 11824648, 5359238500)
  | _ => (509355, 85087324, 29339723, 16901923192)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_291_89_41.symm
  | 1, _ => groupStats_230_71_32.symm
  | 2, _ => groupStats_230_71_32.symm
  | 3, _ => groupStats_230_71_32.symm
  | 4, _ => groupStats_230_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 2351⟩
  | 1 => ⟨239, 75, 34, 3200000, 2329⟩
  | 2 => ⟨239, 75, 34, 3200000, 20487⟩
  | 3 => ⟨239, 75, 34, 3200000, 345202⟩
  | 4 => ⟨239, 75, 34, 3200000, 345522⟩
  | _ => ⟨323, 109, 54, 4200000, 2351⟩
private def bonds : List AQInterval := [⟨0, 306, 9, 1308676, 1505895, 38563494669, 36533032611, 0⟩, ⟨1, 216, 6, 1505896, 1685051, 0, 0, 0⟩, ⟨2, 185, 4, 1685052, 1964788, 95039353200, 94770782700, 0⟩, ⟨3, 185, 4, 1964789, 2466532, 64703376720, 64447907220, 0⟩, ⟨4, 144, 1, 2466533, 4434613, 252911862555, 252825919995, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (748413, 136090008, 50899239, 29188978002)
  | 1 => (256740, 33806080, 11762652, 5289410500)
  | 2 => (256740, 33806080, 11762652, 5289410500)
  | 3 => (256740, 33806080, 11762652, 5289410500)
  | 4 => (256740, 33806080, 11762652, 5289410500)
  | _ => (748413, 136090008, 50899239, 29188978002)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_313_105_52.symm
  | 1, _ => groupStats_229_71_32.symm
  | 2, _ => groupStats_229_71_32.symm
  | 3, _ => groupStats_229_71_32.symm
  | 4, _ => groupStats_229_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 345264⟩
  | 3 => ⟨239, 75, 34, 3200000, 345261⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 8, 1439747, 1663416, 754745286, 0, 0⟩, ⟨1, 224, 6, 1663417, 1880413, 0, 0, 0⟩, ⟨2, 181, 4, 1880414, 2261907, 55487400240, 55242411540, 0⟩, ⟨3, 177, 3, 2261908, 2952427, 107951547975, 107758701255, 0⟩, ⟨4, 179, 2, 2952428, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_96_45, tailRank_96_45)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_96_45, tailRank_96_45)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_96_45.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (590824, 100550710, 36687599, 20234415370)
  | 1 => (255420, 33503800, 11700656, 5220188380)
  | 2 => (255420, 33503800, 11700656, 5220188380)
  | 3 => (255420, 33503800, 11700656, 5220188380)
  | 4 => (255420, 33503800, 11700656, 5220188380)
  | _ => (590824, 100550710, 36687599, 20234415370)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_294_96_45.symm
  | 1, _ => groupStats_228_71_32.symm
  | 2, _ => groupStats_228_71_32.symm
  | 3, _ => groupStats_228_71_32.symm
  | 4, _ => groupStats_228_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2351⟩
  | 2 => ⟨239, 75, 34, 3200000, 345202⟩
  | 3 => ⟨239, 75, 34, 3200000, 345210⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 305, 8, 1570818, 1648935, 154244697555, 152442646668, 0⟩, ⟨0, 311, 8, 1648936, 1787280, 40122345350, 38350056362, 0⟩, ⟨1, 210, 5, 1787281, 2009882, 20323388296, 19729981866, 0⟩, ⟨2, 186, 4, 2009883, 2456458, 36671394360, 36426405660, 0⟩, ⟨3, 182, 3, 2456459, 3251275, 96623539155, 96428596275, 0⟩, ⟨4, 181, 2, 3251276, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (742689, 134301258, 50499513, 28629992196)
  | 1 => (254100, 33202840, 11638660, 5151569500)
  | 2 => (254100, 33202840, 11638660, 5151569500)
  | 3 => (254100, 33202840, 11638660, 5151569500)
  | 4 => (254100, 33202840, 11638660, 5151569500)
  | _ => (742689, 134301258, 50499513, 28629992196)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_311_105_52.symm
  | 1, _ => groupStats_227_71_32.symm
  | 2, _ => groupStats_227_71_32.symm
  | 3, _ => groupStats_227_71_32.symm
  | 4, _ => groupStats_227_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 2966⟩
  | 2 => ⟨239, 75, 34, 3200000, 345189⟩
  | 3 => ⟨239, 75, 34, 3200000, 345326⟩
  | 4 => ⟨239, 75, 34, 3200000, 2262⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 8, 1701889, 1863038, 59177626359, 57356296755, 0⟩, ⟨1, 211, 5, 1863039, 2125015, 6191106975, 5835807855, 0⟩, ⟨2, 189, 4, 2125016, 2607039, 43583376720, 43330527420, 0⟩, ⟨3, 166, 2, 2607040, 3608235, 167999706000, 167862145500, 0⟩, ⟨4, 182, 2, 3608236, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (739827, 133411176, 50299650, 28353176694)
  | 1 => (252780, 32903200, 11576664, 5083551220)
  | 2 => (252780, 32903200, 11576664, 5083551220)
  | 3 => (252780, 32903200, 11576664, 5083551220)
  | 4 => (252780, 32903200, 11576664, 5083551220)
  | _ => (739827, 133411176, 50299650, 28353176694)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_310_105_52.symm
  | 1, _ => groupStats_226_71_32.symm
  | 2, _ => groupStats_226_71_32.symm
  | 3, _ => groupStats_226_71_32.symm
  | 4, _ => groupStats_226_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344763⟩
  | 4 => ⟨239, 75, 34, 3200000, 344403⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 321, 8, 1832960, 2088836, 0, 0, 0⟩, ⟨1, 233, 5, 2088837, 2248354, 12149382646, 11743985699, 0⟩, ⟨2, 235, 5, 2248355, 2505328, 0, 0, 0⟩, ⟨3, 212, 4, 2505329, 2818946, 35903288520, 35616376620, 0⟩, ⟨4, 247, 5, 2818947, 3240510, 0, 0, 0⟩, ⟨2, 204, 2, 3240511, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (736965, 132523956, 50099787, 28078138494)
  | 1 => (251460, 32604880, 11514668, 5016130900)
  | 2 => (251460, 32604880, 11514668, 5016130900)
  | 3 => (251460, 32604880, 11514668, 5016130900)
  | 4 => (251460, 32604880, 11514668, 5016130900)
  | _ => (736965, 132523956, 50099787, 28078138494)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_309_105_52.symm
  | 1, _ => groupStats_225_71_32.symm
  | 2, _ => groupStats_225_71_32.symm
  | 3, _ => groupStats_225_71_32.symm
  | 4, _ => groupStats_225_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45498⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 229699⟩
  | 3 => ⟨239, 75, 34, 3200000, 229727⟩
  | 4 => ⟨239, 75, 34, 3200000, 344743⟩
  | 5 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨323, 109, 54, 4200000, 45498⟩
private def bonds : List AQInterval := [⟨0, 307, 7, 1964031, 2216556, 186190533655, 184637994886, 0⟩, ⟨1, 234, 5, 2216557, 2447772, 0, 0, 0⟩, ⟨2, 237, 5, 2447773, 2749782, 0, 0, 0⟩, ⟨3, 244, 5, 2749783, 3120729, 0, 0, 0⟩, ⟨4, 209, 3, 3120730, 3713395, 70799473005, 70581472365, 0⟩, ⟨5, 198, 2, 3713396, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (734103, 131639598, 49899924, 27804871872)
  | 1 => (250140, 32307880, 11452672, 4949305900)
  | 2 => (250140, 32307880, 11452672, 4949305900)
  | 3 => (250140, 32307880, 11452672, 4949305900)
  | 4 => (250140, 32307880, 11452672, 4949305900)
  | 5 => (250140, 32307880, 11452672, 4949305900)
  | _ => (734103, 131639598, 49899924, 27804871872)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_308_105_52.symm
  | 1, _ => groupStats_224_71_32.symm
  | 2, _ => groupStats_224_71_32.symm
  | 3, _ => groupStats_224_71_32.symm
  | 4, _ => groupStats_224_71_32.symm
  | 5, _ => groupStats_224_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 68279⟩
  | 3 => ⟨239, 75, 34, 3200000, 68290⟩
  | 4 => ⟨239, 75, 34, 3200000, 344816⟩
  | 5 => ⟨239, 75, 34, 3200000, 344885⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 233, 5, 2095102, 2186379, 11134982646, 10729711548, 0⟩, ⟨1, 232, 5, 2186380, 2378725, 0, 0, 0⟩, ⟨2, 235, 5, 2378726, 2663074, 0, 0, 0⟩, ⟨3, 241, 5, 2663075, 2970986, 0, 0, 0⟩, ⟨4, 204, 3, 2970987, 3426298, 82127481825, 81911577345, 0⟩, ⟨5, 171, 1, 3426299, 4434613, 280847831685, 280746167925, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | 5 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | 5, _ => rank_eq_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248820, 32012200, 11390676, 4883073580)
  | 1 => (248820, 32012200, 11390676, 4883073580)
  | 2 => (248820, 32012200, 11390676, 4883073580)
  | 3 => (248820, 32012200, 11390676, 4883073580)
  | 4 => (248820, 32012200, 11390676, 4883073580)
  | 5 => (248820, 32012200, 11390676, 4883073580)
  | _ => (248820, 32012200, 11390676, 4883073580)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_223_71_32.symm
  | 1, _ => groupStats_223_71_32.symm
  | 2, _ => groupStats_223_71_32.symm
  | 3, _ => groupStats_223_71_32.symm
  | 4, _ => groupStats_223_71_32.symm
  | 5, _ => groupStats_223_71_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 4 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 342758⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344800⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 326, 7, 2226173, 2450219, 19269829106, 17691562355, 0⟩, ⟨1, 309, 6, 2450220, 2739742, 167622985751, 166331084231, 0⟩, ⟨2, 236, 4, 2739743, 3058053, 30943194780, 30619683450, 0⟩, ⟨3, 206, 3, 3058054, 3559390, 62447486235, 62235774075, 0⟩, ⟨2, 216, 2, 3559391, 4434613, 236002788735, 235810237383, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_105_52, tailRank_105_52)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_105_52.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (728379, 129879468, 49500198, 27263630466)
  | 1 => (728379, 129879468, 49500198, 27263630466)
  | 2 => (247500, 31717840, 11328680, 4817431300)
  | 3 => (247500, 31717840, 11328680, 4817431300)
  | _ => (728379, 129879468, 49500198, 27263630466)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_306_105_52.symm
  | 1, _ => groupStats_306_105_52.symm
  | 2, _ => groupStats_222_71_32.symm
  | 3, _ => groupStats_222_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68038⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1097⟩
  | 3 => ⟨239, 75, 34, 3200000, 344736⟩
  | 4 => ⟨239, 75, 34, 3200000, 344711⟩
  | _ => ⟨323, 109, 54, 4200000, 68038⟩
private def bonds : List AQInterval := [⟨0, 308, 6, 2357244, 2687594, 160142804004, 158858855982, 0⟩, ⟨1, 233, 4, 2687595, 2947138, 23733612218, 23417918215, 0⟩, ⟨2, 243, 4, 2947139, 3345667, 16927177480, 16598536910, 0⟩, ⟨3, 213, 3, 3345668, 3958156, 56687468595, 56469467955, 0⟩, ⟨4, 202, 2, 3958157, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | 4 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | 4, _ => rank_eq_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (725517, 129003696, 49300335, 26995644234)
  | 1 => (246180, 31424800, 11266684, 4752376420)
  | 2 => (246180, 31424800, 11266684, 4752376420)
  | 3 => (246180, 31424800, 11266684, 4752376420)
  | 4 => (246180, 31424800, 11266684, 4752376420)
  | _ => (725517, 129003696, 49300335, 26995644234)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_305_105_52.symm
  | 1, _ => groupStats_221_71_32.symm
  | 2, _ => groupStats_221_71_32.symm
  | 3, _ => groupStats_221_71_32.symm
  | 4, _ => groupStats_221_71_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 4 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152527⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344760⟩
  | 3 => ⟨239, 75, 34, 3200000, 344822⟩
  | _ => ⟨323, 109, 54, 4200000, 152527⟩
private def bonds : List AQInterval := [⟨0, 314, 6, 2488315, 2863900, 195162294991, 193831758622, 0⟩, ⟨1, 240, 4, 2863901, 3216039, 39359171750, 39025473400, 0⟩, ⟨2, 210, 3, 3216040, 3757755, 73583468595, 73363371795, 0⟩, ⟨3, 196, 2, 3757756, 4434613, 150719653080, 150563227140, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (722655, 128130786, 49100472, 26729406684)
  | 1 => (244860, 31133080, 11204688, 4687906300)
  | 2 => (244860, 31133080, 11204688, 4687906300)
  | 3 => (244860, 31133080, 11204688, 4687906300)
  | _ => (722655, 128130786, 49100472, 26729406684)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_304_105_52.symm
  | 1, _ => groupStats_220_71_32.symm
  | 2, _ => groupStats_220_71_32.symm
  | 3, _ => groupStats_220_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344747⟩
  | 3 => ⟨239, 75, 34, 3200000, 344803⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 319, 6, 2619386, 2941440, 0, 0, 0⟩, ⟨1, 242, 4, 2941441, 3308661, 13784783229, 13458814866, 0⟩, ⟨2, 212, 3, 3308662, 3879385, 53903473005, 53687568525, 0⟩, ⟨3, 198, 2, 3879386, 4434613, 138047653080, 137892799260, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719793, 127260738, 48900609, 26464912092)
  | 1 => (243540, 30842680, 11142692, 4624018300)
  | 2 => (243540, 30842680, 11142692, 4624018300)
  | 3 => (243540, 30842680, 11142692, 4624018300)
  | _ => (719793, 127260738, 48900609, 26464912092)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_303_105_52.symm
  | 1, _ => groupStats_219_71_32.symm
  | 2, _ => groupStats_219_71_32.symm
  | 3, _ => groupStats_219_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344772⟩
  | 2 => ⟨239, 75, 34, 3200000, 345437⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 4, 2750457, 2939527, 25320806392, 25002602555, 0⟩, ⟨0, 237, 4, 2939528, 3298609, 2264812218, 1951781688, 0⟩, ⟨1, 211, 3, 3298610, 3840811, 51119477415, 50905669095, 0⟩, ⟨2, 176, 2, 3840812, 4434613, 66239717760, 66119450580, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (242220, 30553600, 11080696, 4560709780)
  | 1 => (242220, 30553600, 11080696, 4560709780)
  | 2 => (242220, 30553600, 11080696, 4560709780)
  | _ => (242220, 30553600, 11080696, 4560709780)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_218_71_32.symm
  | 1, _ => groupStats_218_71_32.symm
  | 2, _ => groupStats_218_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344791⟩
  | 2 => ⟨239, 75, 34, 3200000, 344705⟩
  | 3 => ⟨239, 75, 34, 3200000, 344763⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 235, 4, 2881528, 3219330, 0, 0, 0⟩, ⟨1, 209, 3, 3219331, 3701006, 70799473005, 70581472365, 0⟩, ⟨2, 220, 3, 3701007, 4295713, 25679464185, 25463559705, 0⟩, ⟨3, 204, 2, 4295714, 4434613, 119231647200, 119076793380, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | 3 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | 3, _ => rank_eq_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240900, 30265840, 11018700, 4497978100)
  | 1 => (240900, 30265840, 11018700, 4497978100)
  | 2 => (240900, 30265840, 11018700, 4497978100)
  | 3 => (240900, 30265840, 11018700, 4497978100)
  | _ => (240900, 30265840, 11018700, 4497978100)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_217_71_32.symm
  | 1, _ => groupStats_217_71_32.symm
  | 2, _ => groupStats_217_71_32.symm
  | 3, _ => groupStats_217_71_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 4 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344733⟩
  | 2 => ⟨239, 75, 34, 3200000, 345439⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 242, 4, 3012599, 3457969, 12088783229, 11763025276, 0⟩, ⟨1, 215, 3, 3457970, 4025292, 37007473005, 36793664685, 0⟩, ⟨2, 178, 2, 4025293, 4434613, 53567717760, 53449022700, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239580, 29979400, 10956704, 4435820620)
  | 1 => (239580, 29979400, 10956704, 4435820620)
  | 2 => (239580, 29979400, 10956704, 4435820620)
  | _ => (239580, 29979400, 10956704, 4435820620)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_216_71_32.symm
  | 1, _ => groupStats_216_71_32.symm
  | 2, _ => groupStats_216_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 30514⟩
  | 1 => ⟨239, 75, 34, 3200000, 344721⟩
  | 2 => ⟨239, 75, 34, 3200000, 344858⟩
  | _ => ⟨239, 75, 34, 3200000, 30514⟩
private def bonds : List AQInterval := [⟨0, 241, 4, 3143670, 3553476, 0, 0, 0⟩, ⟨1, 217, 3, 3553477, 4134987, 42575464185, 42357463545, 0⟩, ⟨2, 199, 2, 4134988, 4434613, 102911661900, 102764668680, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238260, 29694280, 10894708, 4374234700)
  | 1 => (238260, 29694280, 10894708, 4374234700)
  | 2 => (238260, 29694280, 10894708, 4374234700)
  | _ => (238260, 29694280, 10894708, 4374234700)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_215_71_32.symm
  | 1, _ => groupStats_215_71_32.symm
  | 2, _ => groupStats_215_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 344696⟩
  | 2 => ⟨239, 75, 34, 3200000, 344811⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 212, 3, 3274741, 3802215, 38732322916, 38538115280, 0⟩, ⟨1, 222, 3, 3802216, 4351319, 5999468595, 5787756435, 0⟩, ⟨2, 203, 2, 4351320, 4434613, 96767656020, 96619090680, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_29, tailRank_67_29)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | 2 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_67_29, tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_67_29.symm
  | 1, _ => rank_eq_71_32.symm
  | 2, _ => rank_eq_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (178425, 19375005, 7643060, 2467596105)
  | 1 => (236940, 29410480, 10832712, 4313217700)
  | 2 => (236940, 29410480, 10832712, 4313217700)
  | _ => (178425, 19375005, 7643060, 2467596105)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_185_67_29.symm
  | 1, _ => groupStats_214_71_32.symm
  | 2, _ => groupStats_214_71_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 4 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 344706⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 216, 3, 3405812, 4000953, 25711519170, 25517439765, 0⟩, ⟨1, 225, 3, 4000954, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_67_29, tailRank_67_29)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_67_29, tailRank_67_29)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_67_29.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (177255, 19158555, 7591395, 2427552855)
  | 1 => (235620, 29128000, 10770716, 4252766980)
  | _ => (177255, 19158555, 7591395, 2427552855)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_184_67_29.symm
  | 1, _ => groupStats_213_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13807⟩
  | 1 => ⟨239, 75, 34, 3200000, 344871⟩
  | _ => ⟨323, 109, 54, 4200000, 13807⟩
private def bonds : List AQInterval := [⟨0, 289, 4, 3536883, 4176865, 260402265760, 259609758083, 0⟩, ⟨1, 199, 2, 4176866, 4434613, 102911661900, 102764668680, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_105_52, tailRank_105_52)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_105_52, tailRank_105_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_105_52.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699759, 121250538, 47501568, 24661771956)
  | 1 => (234300, 28846840, 10708720, 4192879900)
  | _ => (699759, 121250538, 47501568, 24661771956)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_296_105_52.symm
  | 1, _ => groupStats_212_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 30541⟩
  | 1 => ⟨239, 75, 34, 3200000, 344827⟩
  | _ => ⟨239, 75, 34, 3200000, 30541⟩
private def bonds : List AQInterval := [⟨0, 222, 3, 3667954, 4310545, 31244255365, 31024158962, 0⟩, ⟨1, 202, 2, 4310546, 4434613, 93503658960, 93356665740, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (232980, 28567000, 10646724, 4133553820)
  | 1 => (232980, 28567000, 10646724, 4133553820)
  | _ => (232980, 28567000, 10646724, 4133553820)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_211_71_32.symm
  | 1, _ => groupStats_211_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 68321⟩
  | 1 => ⟨239, 75, 34, 3200000, 344825⟩
  | _ => ⟨239, 75, 34, 3200000, 68321⟩
private def bonds : List AQInterval := [⟨0, 225, 3, 3799025, 4394356, 14348255365, 14130255122, 0⟩, ⟨1, 203, 2, 4394357, 4434613, 96767656020, 96619090680, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (231660, 28288480, 10584728, 4074786100)
  | 1 => (231660, 28288480, 10584728, 4074786100)
  | _ => (231660, 28288480, 10584728, 4074786100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_210_71_32.symm
  | 1, _ => groupStats_210_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 102327⟩
  | 1 => ⟨239, 75, 34, 3200000, 344825⟩
  | _ => ⟨239, 75, 34, 3200000, 102327⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3930096, 4394064, 19852246545, 19630061922, 0⟩, ⟨1, 203, 2, 4394065, 4434613, 96767656020, 96619090680, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | 1 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | 1, _ => rank_eq_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230340, 28011280, 10522732, 4016574100)
  | 1 => (230340, 28011280, 10522732, 4016574100)
  | _ => (230340, 28011280, 10522732, 4016574100)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_209_71_32.symm
  | 1, _ => groupStats_209_71_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 4 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 4061167, 4434613, 31695398255, 31452573205, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229020, 27735400, 10460736, 3958915180)
  | _ => (229020, 27735400, 10460736, 3958915180)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_208_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 246, 3, 4192238, 4434613, 19663389579, 19418612877, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227700, 27460840, 10398740, 3901806700)
  | _ => (227700, 27460840, 10398740, 3901806700)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_207_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 249, 3, 4323309, 4434613, 2767389579, 2524709037, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_32, tailRank_71_32)
  | _ => (baseRank_71_32, tailRank_71_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 4) (b.u - 2)
  | 0, _ => rank_eq_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226380, 27187600, 10336744, 3845246020)
  | _ => (226380, 27187600, 10336744, 3845246020)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 4) (b.u - 2)
  | 0, _ => groupStats_206_71_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 4 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 4 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 4 - 2 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 4 1481 2030 ≤ 4434613) : HasBook d 4 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => exact p2.offer
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R4H2

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece0

section BundlePiece1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R5H1

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344483⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 255, 8, 520219, 871632, 105701031216, 103874109867, 0⟩, ⟨1, 200, 6, 871633, 1102655, 40690000886, 40208904376, 0⟩, ⟨2, 208, 6, 1102656, 1326544, 0, 0, 0⟩, ⟨3, 210, 6, 1326545, 1609052, 0, 0, 0⟩, ⟨1, 196, 2, 1609053, 4434613, 308820737518, 308546070421, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_42, tailRank_88_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_88_42, tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_88_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (511313, 86581661, 29201515, 17474574479)
  | 1 => (259692, 34918561, 11778875, 5597532829)
  | 2 => (259692, 34918561, 11778875, 5597532829)
  | 3 => (259692, 34918561, 11778875, 5597532829)
  | _ => (511313, 86581661, 29201515, 17474574479)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_296_88_42.symm
  | 1, _ => groupStats_235_70_33.symm
  | 2, _ => groupStats_235_70_33.symm
  | 3, _ => groupStats_235_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344471⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 262, 8, 651290, 1027217, 47496231216, 45676530900, 0⟩, ⟨1, 207, 6, 1027218, 1233385, 12734792189, 12253711162, 0⟩, ⟨2, 214, 6, 1233386, 1462945, 0, 0, 0⟩, ⟨3, 215, 6, 1462946, 1755418, 0, 0, 0⟩, ⟨1, 185, 1, 1755419, 4434613, 436214196525, 436079299101, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_42, tailRank_88_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_88_42, tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_88_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (509292, 85983445, 29083394, 17297502543)
  | 1 => (258400, 34614941, 11718882, 5526182129)
  | 2 => (258400, 34614941, 11718882, 5526182129)
  | 3 => (258400, 34614941, 11718882, 5526182129)
  | _ => (509292, 85983445, 29083394, 17297502543)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_295_88_42.symm
  | 1, _ => groupStats_234_70_33.symm
  | 2, _ => groupStats_234_70_33.symm
  | 3, _ => groupStats_234_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344518⟩
  | 3 => ⟨239, 75, 34, 3200000, 344523⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 204, 6, 782361, 1127729, 43857413950, 43142910818, 0⟩, ⟨1, 209, 6, 1127730, 1332458, 0, 0, 0⟩, ⟨2, 209, 6, 1332459, 1575671, 0, 0, 0⟩, ⟨3, 217, 6, 1575672, 1841828, 0, 0, 0⟩, ⟨0, 192, 3, 1841829, 2521103, 60579845389, 60217798666, 0⟩, ⟨0, 226, 3, 2521104, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257108, 34312613, 11658889, 5455437377)
  | 1 => (257108, 34312613, 11658889, 5455437377)
  | 2 => (257108, 34312613, 11658889, 5455437377)
  | 3 => (257108, 34312613, 11658889, 5455437377)
  | _ => (257108, 34312613, 11658889, 5455437377)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_233_70_33.symm
  | 1, _ => groupStats_233_70_33.symm
  | 2, _ => groupStats_233_70_33.symm
  | 3, _ => groupStats_233_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 153279⟩
  | 3 => ⟨239, 75, 34, 3200000, 344743⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 210, 6, 913432, 1256273, 14916613950, 14205701286, 0⟩, ⟨1, 215, 6, 1256274, 1481027, 0, 0, 0⟩, ⟨2, 215, 6, 1481028, 1739890, 0, 0, 0⟩, ⟨3, 215, 6, 1739891, 2022239, 0, 0, 0⟩, ⟨0, 196, 3, 2022240, 2780390, 40024661939, 39665165343, 0⟩, ⟨0, 228, 3, 2780391, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (255816, 34011577, 11598896, 5385295989)
  | 1 => (255816, 34011577, 11598896, 5385295989)
  | 2 => (255816, 34011577, 11598896, 5385295989)
  | 3 => (255816, 34011577, 11598896, 5385295989)
  | _ => (255816, 34011577, 11598896, 5385295989)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_232_70_33.symm
  | 1, _ => groupStats_232_70_33.symm
  | 2, _ => groupStats_232_70_33.symm
  | 3, _ => groupStats_232_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344492⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 268, 7, 1044503, 1348165, 90063202314, 88464947010, 0⟩, ⟨1, 210, 5, 1348166, 1560331, 50978204361, 50576611071, 0⟩, ⟨1, 218, 5, 1560332, 1792650, 30818182646, 30410469601, 0⟩, ⟨2, 225, 5, 1792651, 2068662, 0, 0, 0⟩, ⟨3, 223, 5, 2068663, 2445117, 0, 0, 0⟩, ⟨1, 202, 2, 2445118, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_42, tailRank_88_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_88_42, tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_88_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (503229, 84200923, 28729031, 16773437033)
  | 1 => (254524, 33711833, 11538903, 5315755381)
  | 2 => (254524, 33711833, 11538903, 5315755381)
  | 3 => (254524, 33711833, 11538903, 5315755381)
  | _ => (503229, 84200923, 28729031, 16773437033)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_292_88_42.symm
  | 1, _ => groupStats_231_70_33.symm
  | 2, _ => groupStats_231_70_33.symm
  | 3, _ => groupStats_231_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344514⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 295, 8, 1175574, 1506464, 28758713283, 26119723712, 0⟩, ⟨1, 216, 5, 1506465, 1738703, 27634197104, 27232618900, 0⟩, ⟨2, 223, 5, 1738704, 1987221, 6011782646, 5607147145, 0⟩, ⟨3, 220, 5, 1987222, 2312278, 0, 0, 0⟩, ⟨1, 216, 4, 2312279, 2795183, 0, 0, 0⟩, ⟨1, 203, 2, 2795184, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (738767, 134537055, 49785762, 28931118533)
  | 1 => (253232, 33413381, 11478910, 5246812969)
  | 2 => (253232, 33413381, 11478910, 5246812969)
  | 3 => (253232, 33413381, 11478910, 5246812969)
  | _ => (738767, 134537055, 49785762, 28931118533)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_314_104_53.symm
  | 1, _ => groupStats_230_70_33.symm
  | 2, _ => groupStats_230_70_33.symm
  | 3, _ => groupStats_230_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344512⟩
  | 4 => ⟨239, 75, 34, 3200000, 344471⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 6, 1306645, 1568069, 42313955556, 41493911562, 0⟩, ⟨1, 218, 5, 1568070, 1785864, 30341382646, 29933728754, 0⟩, ⟨2, 224, 5, 1785865, 2021435, 7310975449, 6903321557, 0⟩, ⟨3, 221, 5, 2021436, 2329395, 0, 0, 0⟩, ⟨4, 231, 5, 2329396, 2694110, 0, 0, 0⟩, ⟨1, 205, 2, 2694111, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421701, 66251605, 22720383, 12387746203)
  | 1 => (251940, 33116221, 11418917, 5178466169)
  | 2 => (251940, 33116221, 11418917, 5178466169)
  | 3 => (251940, 33116221, 11418917, 5178466169)
  | 4 => (251940, 33116221, 11418917, 5178466169)
  | _ => (421701, 66251605, 22720383, 12387746203)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_274_83_42.symm
  | 1, _ => groupStats_229_70_33.symm
  | 2, _ => groupStats_229_70_33.symm
  | 3, _ => groupStats_229_70_33.symm
  | 4, _ => groupStats_229_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344501⟩
  | 3 => ⟨239, 75, 34, 3200000, 344533⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 263, 6, 1437716, 1747115, 17029955556, 16214930436, 0⟩, ⟨1, 223, 5, 1747116, 1960194, 5534982646, 5130406298, 0⟩, ⟨1, 226, 5, 1960195, 2222062, 0, 0, 0⟩, ⟨2, 227, 5, 2222063, 2557452, 0, 0, 0⟩, ⟨3, 221, 4, 2557453, 2981235, 0, 0, 0⟩, ⟨4, 206, 2, 2981236, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_42, tailRank_83_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_83_42, tailRank_83_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_83_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (419895, 65756761, 22620752, 12252158947)
  | 1 => (250648, 32820353, 11358924, 5110712397)
  | 2 => (250648, 32820353, 11358924, 5110712397)
  | 3 => (250648, 32820353, 11358924, 5110712397)
  | 4 => (250648, 32820353, 11358924, 5110712397)
  | _ => (419895, 65756761, 22620752, 12252158947)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_273_83_42.symm
  | 1, _ => groupStats_228_70_33.symm
  | 2, _ => groupStats_228_70_33.symm
  | 3, _ => groupStats_228_70_33.symm
  | 4, _ => groupStats_228_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 229762⟩
  | 3 => ⟨239, 75, 34, 3200000, 153334⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 222, 5, 1568787, 1824556, 24833711625, 24239745633, 0⟩, ⟨1, 226, 5, 1824557, 2049931, 0, 0, 0⟩, ⟨1, 230, 5, 2049932, 2313024, 0, 0, 0⟩, ⟨2, 230, 5, 2313025, 2642351, 0, 0, 0⟩, ⟨3, 235, 5, 2642352, 3072410, 0, 0, 0⟩, ⟨1, 202, 2, 3072411, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249356, 32525777, 11298931, 5043549069)
  | 1 => (249356, 32525777, 11298931, 5043549069)
  | 2 => (249356, 32525777, 11298931, 5043549069)
  | 3 => (249356, 32525777, 11298931, 5043549069)
  | _ => (249356, 32525777, 11298931, 5043549069)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_227_70_33.symm
  | 1, _ => groupStats_227_70_33.symm
  | 2, _ => groupStats_227_70_33.symm
  | 3, _ => groupStats_227_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 13736⟩
  | 2 => ⟨239, 75, 34, 3200000, 9266⟩
  | 3 => ⟨239, 75, 34, 3200000, 9274⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 225, 5, 1699858, 1947442, 27311625, 0, 0⟩, ⟨1, 225, 5, 1947443, 2171807, 0, 0, 0⟩, ⟨2, 225, 5, 2171808, 2453585, 0, 0, 0⟩, ⟨3, 222, 5, 2453586, 2795068, 0, 0, 0⟩, ⟨0, 240, 4, 2795069, 3238711, 0, 0, 0⟩, ⟨0, 204, 2, 3238712, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248064, 32232493, 11238938, 4976973601)
  | 1 => (248064, 32232493, 11238938, 4976973601)
  | 2 => (248064, 32232493, 11238938, 4976973601)
  | 3 => (248064, 32232493, 11238938, 4976973601)
  | _ => (248064, 32232493, 11238938, 4976973601)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_226_70_33.symm
  | 1, _ => groupStats_226_70_33.symm
  | 2, _ => groupStats_226_70_33.symm
  | 3, _ => groupStats_226_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 344766⟩
  | 4 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 6, 1830929, 2118141, 29626392453, 28666920471, 0⟩, ⟨1, 220, 4, 2118142, 2357760, 68639194780, 68311006790, 0⟩, ⟨2, 219, 4, 2357761, 2648804, 0, 0, 0⟩, ⟨1, 235, 4, 2648805, 3047661, 13279177480, 12950989490, 0⟩, ⟨3, 207, 3, 3047662, 3584112, 36943481825, 36733182985, 0⟩, ⟨4, 200, 2, 3584113, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_42, tailRank_88_42)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_88_42, tailRank_88_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_88_42.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (491103, 80690446, 28020305, 15757118574)
  | 1 => (246772, 31940501, 11178945, 4910983409)
  | 2 => (246772, 31940501, 11178945, 4910983409)
  | 3 => (246772, 31940501, 11178945, 4910983409)
  | 4 => (246772, 31940501, 11178945, 4910983409)
  | _ => (491103, 80690446, 28020305, 15757118574)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_286_88_42.symm
  | 1, _ => groupStats_225_70_33.symm
  | 2, _ => groupStats_225_70_33.symm
  | 3, _ => groupStats_225_70_33.symm
  | 4, _ => groupStats_225_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344795⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 295, 6, 1962000, 2275508, 77637618688, 76047405413, 0⟩, ⟨1, 216, 4, 2275509, 2530615, 0, 0, 0⟩, ⟨2, 231, 4, 2530616, 2868497, 4972000579, 4654013504, 0⟩, ⟨3, 203, 3, 2868498, 3289898, 51055486235, 50845187395, 0⟩, ⟨2, 233, 3, 3289899, 3978380, 77788180955, 77532769417, 0⟩, ⟨2, 239, 3, 3978381, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_95_46, tailRank_95_46)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_95_46, tailRank_95_46)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_95_46.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (572225, 96102075, 35208499, 19079004925)
  | 1 => (245480, 31649801, 11118952, 4845575909)
  | 2 => (245480, 31649801, 11118952, 4845575909)
  | 3 => (245480, 31649801, 11118952, 4845575909)
  | _ => (572225, 96102075, 35208499, 19079004925)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_290_95_46.symm
  | 1, _ => groupStats_224_70_33.symm
  | 2, _ => groupStats_224_70_33.symm
  | 3, _ => groupStats_224_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45495⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344786⟩
  | 3 => ⟨239, 75, 34, 3200000, 344800⟩
  | _ => ⟨323, 109, 54, 4200000, 45495⟩
private def bonds : List AQInterval := [⟨0, 301, 6, 2093071, 2422330, 140201113069, 138882948808, 0⟩, ⟨1, 226, 4, 2422331, 2660146, 23458406392, 23140433609, 0⟩, ⟨1, 235, 4, 2660147, 3028475, 12738377480, 12410256583, 0⟩, ⟨2, 206, 3, 3028476, 3511500, 58332273005, 58115819077, 0⟩, ⟨3, 194, 2, 3511501, 4434613, 142578853080, 142423437108, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719104, 128421862, 48425676, 27029214858)
  | 1 => (244188, 31360393, 11058959, 4780748517)
  | 2 => (244188, 31360393, 11058959, 4780748517)
  | 3 => (244188, 31360393, 11058959, 4780748517)
  | _ => (719104, 128421862, 48425676, 27029214858)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_307_104_53.symm
  | 1, _ => groupStats_223_70_33.symm
  | 2, _ => groupStats_223_70_33.symm
  | 3, _ => groupStats_223_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344773⟩
  | 3 => ⟨239, 75, 34, 3200000, 344806⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 6, 2224142, 2485117, 108642116796, 107249015212, 0⟩, ⟨1, 228, 4, 2485118, 2745758, 27051994780, 26728966202, 0⟩, ⟨1, 238, 4, 2745759, 3121270, 0, 0, 0⟩, ⟨2, 208, 3, 3121271, 3620549, 39369077415, 39156726879, 0⟩, ⟨3, 195, 2, 3620550, 4434613, 127180456020, 127028117592, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (716295, 127559499, 48231378, 26764469417)
  | 1 => (242896, 31072277, 10998966, 4716498649)
  | 2 => (242896, 31072277, 10998966, 4716498649)
  | 3 => (242896, 31072277, 10998966, 4716498649)
  | _ => (716295, 127559499, 48231378, 26764469417)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_306_104_53.symm
  | 1, _ => groupStats_222_70_33.symm
  | 2, _ => groupStats_222_70_33.symm
  | 3, _ => groupStats_222_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344787⟩
  | 3 => ⟨239, 75, 34, 3200000, 344397⟩
  | 4 => ⟨239, 75, 34, 3200000, 344909⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 322, 6, 2355213, 2633461, 17065352011, 15694886970, 0⟩, ⟨1, 234, 4, 2633462, 2972372, 10107983229, 9782471019, 0⟩, ⟨2, 205, 3, 2972373, 3380523, 55906677415, 55692275183, 0⟩, ⟨3, 244, 4, 3380524, 3929611, 0, 0, 0⟩, ⟨4, 173, 1, 3929612, 4434613, 251062231685, 250964263201, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | 4 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | 4, _ => rank_eq_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (713486, 126699945, 48037080, 26501445893)
  | 1 => (241604, 30785453, 10938973, 4652823721)
  | 2 => (241604, 30785453, 10938973, 4652823721)
  | 3 => (241604, 30785453, 10938973, 4652823721)
  | 4 => (241604, 30785453, 10938973, 4652823721)
  | _ => (713486, 126699945, 48037080, 26501445893)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_305_104_53.symm
  | 1, _ => groupStats_221_70_33.symm
  | 2, _ => groupStats_221_70_33.symm
  | 3, _ => groupStats_221_70_33.symm
  | 4, _ => groupStats_221_70_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344783⟩
  | 2 => ⟨239, 75, 34, 3200000, 153243⟩
  | 3 => ⟨239, 75, 34, 3200000, 344780⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 4, 2486284, 2666101, 26399194780, 26076247190, 0⟩, ⟨0, 236, 4, 2666102, 3023534, 13247171750, 12916712920, 0⟩, ⟨1, 206, 3, 3023535, 3439013, 58332273005, 58115819077, 0⟩, ⟨2, 245, 4, 3439014, 3986859, 0, 0, 0⟩, ⟨3, 200, 2, 3986860, 4434613, 105369253080, 105218453424, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240312, 30499921, 10878980, 4589721149)
  | 1 => (240312, 30499921, 10878980, 4589721149)
  | 2 => (240312, 30499921, 10878980, 4589721149)
  | 3 => (240312, 30499921, 10878980, 4589721149)
  | _ => (240312, 30499921, 10878980, 4589721149)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_220_70_33.symm
  | 1, _ => groupStats_220_70_33.symm
  | 2, _ => groupStats_220_70_33.symm
  | 3, _ => groupStats_220_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 9259⟩
  | 2 => ⟨239, 75, 34, 3200000, 344738⟩
  | 3 => ⟨239, 75, 34, 3200000, 345443⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 236, 4, 2617355, 2980053, 12603971750, 12273592717, 0⟩, ⟨1, 240, 4, 2980054, 3348814, 0, 0, 0⟩, ⟨2, 213, 3, 3348815, 3858682, 27682668595, 27468266363, 0⟩, ⟨3, 176, 2, 3858683, 4434613, 51878117760, 51759632316, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239020, 30215681, 10818987, 4527188349)
  | 1 => (239020, 30215681, 10818987, 4527188349)
  | 2 => (239020, 30215681, 10818987, 4527188349)
  | 3 => (239020, 30215681, 10818987, 4527188349)
  | _ => (239020, 30215681, 10818987, 4527188349)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_219_70_33.symm
  | 1, _ => groupStats_219_70_33.symm
  | 2, _ => groupStats_219_70_33.symm
  | 3, _ => groupStats_219_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152532⟩
  | 1 => ⟨239, 75, 34, 3200000, 344773⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344763⟩
  | _ => ⟨323, 109, 54, 4200000, 152532⟩
private def bonds : List AQInterval := [⟨0, 307, 5, 2748426, 3181861, 149660098679, 148573527544, 0⟩, ⟨1, 209, 3, 3181862, 3625660, 41794673005, 41580270773, 0⟩, ⟨2, 236, 3, 3625661, 4205892, 36453793911, 36208653954, 0⟩, ⟨3, 203, 2, 4205893, 4434613, 95961250140, 95810450484, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (705059, 124138137, 47454186, 25722650643)
  | 1 => (237728, 29932733, 10758994, 4465222737)
  | 2 => (237728, 29932733, 10758994, 4465222737)
  | 3 => (237728, 29932733, 10758994, 4465222737)
  | _ => (705059, 124138137, 47454186, 25722650643)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_302_104_53.symm
  | 1, _ => groupStats_218_70_33.symm
  | 2, _ => groupStats_218_70_33.symm
  | 3, _ => groupStats_218_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 228557⟩
  | 1 => ⟨239, 75, 34, 3200000, 344763⟩
  | 2 => ⟨239, 75, 34, 3200000, 345450⟩
  | 3 => ⟨239, 75, 34, 3200000, 344742⟩
  | _ => ⟨323, 109, 54, 4200000, 228557⟩
private def bonds : List AQInterval := [⟨0, 312, 5, 2879497, 3340859, 78873298679, 77793418582, 0⟩, ⟨1, 212, 3, 3340860, 3791136, 25257073005, 25044722469, 0⟩, ⟨2, 175, 2, 3791137, 4408543, 48882920700, 48765974028, 0⟩, ⟨3, 206, 2, 4408544, 4434613, 86553247200, 86402447544, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | 3 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | 3, _ => rank_eq_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (702250, 123289819, 47259888, 25466458607)
  | 1 => (236436, 29651077, 10699001, 4403821729)
  | 2 => (236436, 29651077, 10699001, 4403821729)
  | 3 => (236436, 29651077, 10699001, 4403821729)
  | _ => (702250, 123289819, 47259888, 25466458607)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_301_104_53.symm
  | 1, _ => groupStats_217_70_33.symm
  | 2, _ => groupStats_217_70_33.symm
  | 3, _ => groupStats_217_70_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345449⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 317, 5, 3010568, 3423801, 0, 0, 0⟩, ⟨1, 230, 3, 3423802, 3875854, 45183406975, 44942370410, 0⟩, ⟨2, 176, 2, 3875855, 4434613, 51878117760, 51759632316, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (699441, 122444310, 47065590, 25211960398)
  | 1 => (235144, 29370713, 10639008, 4342982741)
  | 2 => (235144, 29370713, 10639008, 4342982741)
  | _ => (699441, 122444310, 47065590, 25211960398)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_300_104_53.symm
  | 1, _ => groupStats_216_70_33.symm
  | 2, _ => groupStats_216_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345421⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 209, 3, 3141639, 3554724, 30783522916, 30590301428, 0⟩, ⟨1, 234, 3, 3554725, 4059661, 54575389579, 54326281607, 0⟩, ⟨2, 179, 2, 4059662, 4434613, 42470114820, 42351629376, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_30, tailRank_66_30)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_66_30, tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_66_30.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176638, 19230602, 7492266, 2459782792)
  | 1 => (233852, 29091641, 10579015, 4282703189)
  | 2 => (233852, 29091641, 10579015, 4282703189)
  | _ => (176638, 19230602, 7492266, 2459782792)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_186_66_30.symm
  | 1, _ => groupStats_215_70_33.symm
  | 2, _ => groupStats_215_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344804⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 213, 3, 3272710, 3763140, 17855519170, 17662414400, 0⟩, ⟨1, 237, 3, 3763141, 4330386, 14540202610, 14301234812, 0⟩, ⟨2, 203, 2, 4330387, 4434613, 77567656020, 77421472680, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_30, tailRank_66_30)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_66_30, tailRank_66_30)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_66_30.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175491, 19017260, 7442170, 2420101180)
  | 1 => (232560, 28813861, 10519022, 4222980489)
  | 2 => (232560, 28813861, 10519022, 4222980489)
  | _ => (175491, 19017260, 7442170, 2420101180)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_185_66_30.symm
  | 1, _ => groupStats_214_70_33.symm
  | 2, _ => groupStats_214_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45518⟩
  | 1 => ⟨239, 75, 34, 3200000, 1097⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 45518⟩
private def bonds : List AQInterval := [⟨0, 301, 4, 3403781, 3813795, 220619718179, 219772381229, 0⟩, ⟨1, 241, 3, 3813796, 4384327, 23855385260, 23608373845, 0⟩, ⟨2, 240, 3, 4384328, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_53, tailRank_104_53)
  | 1 => (baseRank_70_33, tailRank_70_33)
  | 2 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_104_53, tailRank_104_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_104_53.symm
  | 1, _ => rank_eq_70_33.symm
  | 2, _ => rank_eq_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (691014, 119924637, 46482696, 24458572553)
  | 1 => (231268, 28537373, 10459029, 4163812057)
  | 2 => (231268, 28537373, 10459029, 4163812057)
  | _ => (691014, 119924637, 46482696, 24458572553)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_297_104_53.symm
  | 1, _ => groupStats_213_70_33.symm
  | 2, _ => groupStats_213_70_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3534852, 4053064, 48901798255, 48656838536, 0⟩, ⟨0, 245, 3, 4053065, 4434613, 9660180955, 9413221547, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229976, 28262177, 10399036, 4105195309)
  | _ => (229976, 28262177, 10399036, 4105195309)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_212_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 3, 3665923, 4269661, 36776989579, 36530089721, 0⟩, ⟨0, 247, 3, 4269662, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (228684, 27988273, 10339043, 4047127661)
  | _ => (228684, 27988273, 10339043, 4047127661)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_211_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 3796994, 4434613, 22408985260, 22162153289, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227392, 27715661, 10279050, 3989606529)
  | _ => (227392, 27715661, 10279050, 3989606529)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_210_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 3928065, 4434613, 25900176665, 25649499352, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226100, 27444341, 10219057, 3932629329)
  | _ => (226100, 27444341, 10219057, 3932629329)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_209_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 3, 4059136, 4434613, 11368972391, 11118401077, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224808, 27174313, 10159064, 3876193477)
  | _ => (224808, 27174313, 10159064, 3876193477)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_208_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 248, 3, 4190207, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223516, 26905577, 10099071, 3820296389)
  | _ => (223516, 26905577, 10099071, 3820296389)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_207_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨239, 75, 34, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 245, 3, 4321278, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_33, tailRank_70_33)
  | _ => (baseRank_70_33, tailRank_70_33)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 1)
  | 0, _ => rank_eq_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222224, 26638133, 10039078, 3764935481)
  | _ => (222224, 26638133, 10039078, 3764935481)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 1)
  | 0, _ => groupStats_206_70_33.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 5 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 5 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 5 1481 2030 ≤ 4434613) : HasBook d 5 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R5H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece1

section BundlePiece2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R5H2

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 13725⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344505⟩
  | _ => ⟨239, 75, 34, 3200000, 13725⟩
private def bonds : List AQInterval := [⟨0, 195, 7, 389148, 782904, 0, 0, 0⟩, ⟨1, 196, 6, 782905, 1000634, 22504435864, 22039481771, 0⟩, ⟨2, 204, 6, 1000635, 1228936, 0, 0, 0⟩, ⟨3, 206, 6, 1228937, 1512674, 0, 0, 0⟩, ⟨1, 194, 2, 1512675, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (259974, 35086623, 11770198, 5647514301)
  | 1 => (259974, 35086623, 11770198, 5647514301)
  | 2 => (259974, 35086623, 11770198, 5647514301)
  | 3 => (259974, 35086623, 11770198, 5647514301)
  | _ => (259974, 35086623, 11770198, 5647514301)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_236_70_32.symm
  | 1, _ => groupStats_236_70_32.symm
  | 2, _ => groupStats_236_70_32.symm
  | 3, _ => groupStats_236_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 3 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344501⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 258, 8, 520219, 908057, 69269031216, 67446629712, 0⟩, ⟨1, 202, 6, 908058, 1147488, 0, 0, 0⟩, ⟨2, 210, 6, 1147489, 1374775, 0, 0, 0⟩, ⟨3, 211, 6, 1374776, 1662514, 0, 0, 0⟩, ⟨1, 196, 2, 1662515, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_41, tailRank_88_41)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_88_41, tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_88_41.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (510048, 86366616, 29092735, 17431268904)
  | 1 => (258687, 34782891, 11710545, 5575833549)
  | 2 => (258687, 34782891, 11710545, 5575833549)
  | 3 => (258687, 34782891, 11710545, 5575833549)
  | _ => (510048, 86366616, 29092735, 17431268904)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_296_88_41.symm
  | 1, _ => groupStats_235_70_32.symm
  | 2, _ => groupStats_235_70_32.symm
  | 3, _ => groupStats_235_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 20436⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344534⟩
  | 3 => ⟨239, 75, 34, 3200000, 344470⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 20436⟩
private def bonds : List AQInterval := [⟨0, 199, 6, 651290, 1043230, 50398213950, 49682899350, 0⟩, ⟨1, 206, 6, 1043231, 1258363, 0, 0, 0⟩, ⟨2, 206, 6, 1258364, 1492300, 0, 0, 0⟩, ⟨3, 216, 6, 1492301, 1784080, 0, 0, 0⟩, ⟨4, 197, 2, 1784081, 4434613, 294823368931, 294550438383, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (257400, 34480446, 11650892, 5504758974)
  | 1 => (257400, 34480446, 11650892, 5504758974)
  | 2 => (257400, 34480446, 11650892, 5504758974)
  | 3 => (257400, 34480446, 11650892, 5504758974)
  | 4 => (257400, 34480446, 11650892, 5504758974)
  | _ => (257400, 34480446, 11650892, 5504758974)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_234_70_32.symm
  | 1, _ => groupStats_234_70_32.symm
  | 2, _ => groupStats_234_70_32.symm
  | 3, _ => groupStats_234_70_32.symm
  | 4, _ => groupStats_234_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344506⟩
  | 3 => ⟨239, 75, 34, 3200000, 102299⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 204, 6, 782361, 1127729, 21569413950, 20857675923, 0⟩, ⟨1, 210, 6, 1127730, 1350109, 0, 0, 0⟩, ⟨2, 210, 6, 1350110, 1600188, 0, 0, 0⟩, ⟨3, 218, 6, 1600189, 1874161, 0, 0, 0⟩, ⟨0, 182, 2, 1874162, 3396753, 184585330584, 184326076443, 0⟩, ⟨0, 271, 3, 3396754, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (256113, 34179288, 11591239, 5434288002)
  | 1 => (256113, 34179288, 11591239, 5434288002)
  | 2 => (256113, 34179288, 11591239, 5434288002)
  | 3 => (256113, 34179288, 11591239, 5434288002)
  | _ => (256113, 34179288, 11591239, 5434288002)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_233_70_32.symm
  | 1, _ => groupStats_233_70_32.symm
  | 2, _ => groupStats_233_70_32.symm
  | 3, _ => groupStats_233_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 210, 6, 913432, 1256273, 0, 0, 0⟩, ⟨0, 206, 5, 1256274, 1462338, 33189433540, 32801631236, 0⟩, ⟨0, 214, 5, 1462339, 1716632, 12485411635, 12091481636, 0⟩, ⟨1, 223, 5, 1716633, 2001933, 0, 0, 0⟩, ⟨0, 209, 4, 2001934, 2502273, 0, 0, 0⟩, ⟨0, 200, 2, 2502274, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (254826, 33879417, 11531586, 5364418059)
  | 1 => (254826, 33879417, 11531586, 5364418059)
  | _ => (254826, 33879417, 11531586, 5364418059)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_232_70_32.symm
  | 1, _ => groupStats_232_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344518⟩
  | 4 => ⟨239, 75, 34, 3200000, 344554⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 270, 7, 1044503, 1384168, 58191202314, 56596901130, 0⟩, ⟨1, 211, 5, 1384169, 1604101, 39816597104, 39413507521, 0⟩, ⟨2, 218, 5, 1604102, 1849597, 18098182646, 17692047676, 0⟩, ⟨3, 216, 5, 1849598, 2142267, 0, 0, 0⟩, ⟨4, 211, 4, 2142268, 2597678, 42012047364, 41708038659, 0⟩, ⟨1, 202, 2, 2597679, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_41, tailRank_88_41)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_88_41, tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_88_41.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (501984, 83991768, 28621971, 16731866088)
  | 1 => (253539, 33580833, 11471933, 5295146571)
  | 2 => (253539, 33580833, 11471933, 5295146571)
  | 3 => (253539, 33580833, 11471933, 5295146571)
  | 4 => (253539, 33580833, 11471933, 5295146571)
  | _ => (501984, 83991768, 28621971, 16731866088)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_292_88_41.symm
  | 1, _ => groupStats_231_70_32.symm
  | 2, _ => groupStats_231_70_32.symm
  | 3, _ => groupStats_231_70_32.symm
  | 4, _ => groupStats_231_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344527⟩
  | 4 => ⟨239, 75, 34, 3200000, 344557⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 8, 1175574, 1497771, 35369959520, 32730345029, 0⟩, ⟨1, 215, 5, 1497772, 1721643, 13739804361, 13342830960, 0⟩, ⟨2, 223, 5, 1721644, 1967680, 0, 0, 0⟩, ⟨3, 219, 5, 1967681, 2281822, 0, 0, 0⟩, ⟨4, 214, 4, 2281823, 2714145, 19634453241, 19335553926, 0⟩, ⟨1, 203, 2, 2714146, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (738767, 134537055, 49785762, 28931118533)
  | 1 => (252252, 33283536, 11412280, 5226470964)
  | 2 => (252252, 33283536, 11412280, 5226470964)
  | 3 => (252252, 33283536, 11412280, 5226470964)
  | 4 => (252252, 33283536, 11412280, 5226470964)
  | _ => (738767, 134537055, 49785762, 28931118533)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_314_104_52.symm
  | 1, _ => groupStats_230_70_32.symm
  | 2, _ => groupStats_230_70_32.symm
  | 3, _ => groupStats_230_70_32.symm
  | 4, _ => groupStats_230_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344529⟩
  | 4 => ⟨239, 75, 34, 3200000, 229708⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 257, 6, 1306645, 1568069, 42313955556, 41493911562, 0⟩, ⟨1, 218, 5, 1568070, 1785864, 17621382646, 17215306829, 0⟩, ⟨2, 225, 5, 1785865, 2041597, 0, 0, 0⟩, ⟨3, 221, 5, 2041598, 2356537, 0, 0, 0⟩, ⟨4, 234, 5, 2356538, 2742019, 0, 0, 0⟩, ⟨2, 198, 2, 2742020, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_83_41, tailRank_83_41)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_83_41, tailRank_83_41)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_83_41.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421701, 66251605, 22720383, 12387746203)
  | 1 => (250965, 32987526, 11352627, 5158388664)
  | 2 => (250965, 32987526, 11352627, 5158388664)
  | 3 => (250965, 32987526, 11352627, 5158388664)
  | 4 => (250965, 32987526, 11352627, 5158388664)
  | _ => (421701, 66251605, 22720383, 12387746203)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_274_83_41.symm
  | 1, _ => groupStats_229_70_32.symm
  | 2, _ => groupStats_229_70_32.symm
  | 3, _ => groupStats_229_70_32.symm
  | 4, _ => groupStats_229_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 153195⟩
  | 3 => ⟨239, 75, 34, 3200000, 344492⟩
  | 4 => ⟨239, 75, 34, 3200000, 344525⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 218, 5, 1437716, 1747115, 17294982646, 16888947323, 0⟩, ⟨1, 223, 5, 1747116, 1974410, 0, 0, 0⟩, ⟨2, 227, 5, 1974411, 2246763, 0, 0, 0⟩, ⟨3, 228, 5, 2246764, 2590057, 0, 0, 0⟩, ⟨4, 222, 4, 2590058, 3049485, 0, 0, 0⟩, ⟨0, 206, 2, 3049486, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249678, 32692803, 11292974, 5090897097)
  | 1 => (249678, 32692803, 11292974, 5090897097)
  | 2 => (249678, 32692803, 11292974, 5090897097)
  | 3 => (249678, 32692803, 11292974, 5090897097)
  | 4 => (249678, 32692803, 11292974, 5090897097)
  | _ => (249678, 32692803, 11292974, 5090897097)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_228_70_32.symm
  | 1, _ => groupStats_228_70_32.symm
  | 2, _ => groupStats_228_70_32.symm
  | 3, _ => groupStats_228_70_32.symm
  | 4, _ => groupStats_228_70_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 5 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 45629⟩
  | 2 => ⟨239, 75, 34, 3200000, 68289⟩
  | 3 => ⟨239, 75, 34, 3200000, 102394⟩
  | 4 => ⟨239, 75, 34, 3200000, 45674⟩
  | 5 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 222, 5, 1568787, 1824556, 6305711625, 5714044263, 0⟩, ⟨1, 218, 5, 1824557, 2045698, 0, 0, 0⟩, ⟨2, 224, 5, 2045699, 2309613, 0, 0, 0⟩, ⟨3, 218, 5, 2309614, 2631595, 0, 0, 0⟩, ⟨4, 229, 5, 2631596, 3063279, 0, 0, 0⟩, ⟨5, 202, 2, 3063280, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | 5 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | 5, _ => rank_eq_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248391, 32399367, 11233321, 5023993689)
  | 1 => (248391, 32399367, 11233321, 5023993689)
  | 2 => (248391, 32399367, 11233321, 5023993689)
  | 3 => (248391, 32399367, 11233321, 5023993689)
  | 4 => (248391, 32399367, 11233321, 5023993689)
  | 5 => (248391, 32399367, 11233321, 5023993689)
  | _ => (248391, 32399367, 11233321, 5023993689)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_227_70_32.symm
  | 1, _ => groupStats_227_70_32.symm
  | 2, _ => groupStats_227_70_32.symm
  | 3, _ => groupStats_227_70_32.symm
  | 4, _ => groupStats_227_70_32.symm
  | 5, _ => groupStats_227_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 5 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 344417⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 309, 7, 1699858, 1989402, 41271789580, 38961151124, 0⟩, ⟨1, 216, 4, 1989403, 2249771, 51116018055, 50799244212, 0⟩, ⟨2, 215, 4, 2249772, 2534220, 0, 0, 0⟩, ⟨1, 231, 4, 2534221, 2919156, 0, 0, 0⟩, ⟨3, 233, 4, 2919157, 3455994, 0, 0, 0⟩, ⟨1, 236, 3, 3455995, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (727531, 131025805, 49008570, 27833838863)
  | 1 => (247104, 32107218, 11173668, 4957675866)
  | 2 => (247104, 32107218, 11173668, 4957675866)
  | 3 => (247104, 32107218, 11173668, 4957675866)
  | _ => (727531, 131025805, 49008570, 27833838863)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_310_104_52.symm
  | 1, _ => groupStats_226_70_32.symm
  | 2, _ => groupStats_226_70_32.symm
  | 3, _ => groupStats_226_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344749⟩
  | 3 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 6, 1830929, 2116608, 8406173412, 7044774660, 0⟩, ⟨1, 220, 4, 2116609, 2343074, 58399194780, 58072277190, 0⟩, ⟨1, 221, 4, 2343075, 2619847, 4434435621, 4130426916, 0⟩, ⟨1, 234, 4, 2619848, 3012780, 1039183229, 714796117, 0⟩, ⟨2, 207, 3, 3012781, 3552190, 53941868595, 53724208581, 0⟩, ⟨3, 201, 2, 3552191, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_41, tailRank_88_41)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_88_41, tailRank_88_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_88_41.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489888, 80489976, 27915825, 15718062024)
  | 1 => (245817, 31816356, 11114015, 4891941054)
  | 2 => (245817, 31816356, 11114015, 4891941054)
  | 3 => (245817, 31816356, 11114015, 4891941054)
  | _ => (489888, 80489976, 27915825, 15718062024)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_286_88_41.symm
  | 1, _ => groupStats_225_70_32.symm
  | 2, _ => groupStats_225_70_32.symm
  | 3, _ => groupStats_225_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344774⟩
  | 4 => ⟨239, 75, 34, 3200000, 344805⟩
  | 5 => ⟨239, 75, 34, 3200000, 881⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 296, 6, 1962000, 2294136, 55820018688, 54232512159, 0⟩, ⟨1, 216, 4, 2294137, 2539956, 0, 0, 0⟩, ⟨2, 231, 4, 2539957, 2885585, 0, 0, 0⟩, ⟨3, 204, 3, 2885586, 3347519, 46857081825, 46645553079, 0⟩, ⟨4, 192, 2, 3347520, 4253683, 150086053080, 149929705746, 0⟩, ⟨5, 202, 2, 4253684, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | 5 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 6 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | 5, _ => rank_eq_75_34.symm
  | k + 6, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | 5 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 6 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | 5, _ => groupStats_239_75_34.symm
  | k + 6, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_95_45, tailRank_95_45)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | 4 => (baseRank_70_32, tailRank_70_32)
  | 5 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_95_45, tailRank_95_45)
private theorem hpT : ∀ i, decide (i < 6) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_95_45.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | 4, _ => rank_eq_70_32.symm
  | 5, _ => rank_eq_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571251, 95937715, 35117435, 19046456515)
  | 1 => (244530, 31526781, 11054362, 4826786679)
  | 2 => (244530, 31526781, 11054362, 4826786679)
  | 3 => (244530, 31526781, 11054362, 4826786679)
  | 4 => (244530, 31526781, 11054362, 4826786679)
  | 5 => (244530, 31526781, 11054362, 4826786679)
  | _ => (571251, 95937715, 35117435, 19046456515)
private theorem hpS : ∀ i, decide (i < 6) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_290_95_45.symm
  | 1, _ => groupStats_224_70_32.symm
  | 2, _ => groupStats_224_70_32.symm
  | 3, _ => groupStats_224_70_32.symm
  | 4, _ => groupStats_224_70_32.symm
  | 5, _ => groupStats_224_70_32.symm
  | k + 6, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 6 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 6)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 5 2 :=
  ⟨6, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45491⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344754⟩
  | 3 => ⟨239, 75, 34, 3200000, 344775⟩
  | _ => ⟨323, 109, 54, 4200000, 45491⟩
private def bonds : List AQInterval := [⟨0, 302, 6, 2093071, 2396670, 144980694991, 143654901978, 0⟩, ⟨1, 226, 4, 2396671, 2649814, 13538406392, 13221664309, 0⟩, ⟨1, 235, 4, 2649815, 3022959, 2498377480, 2171526983, 0⟩, ⟨2, 207, 3, 3022960, 3526038, 53941868595, 53724208581, 0⟩, ⟨3, 195, 2, 3526039, 4434613, 140678050140, 140521702806, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (719104, 128421862, 48425676, 27029214858)
  | 1 => (243243, 31238493, 10994709, 4762210167)
  | 2 => (243243, 31238493, 10994709, 4762210167)
  | 3 => (243243, 31238493, 10994709, 4762210167)
  | _ => (719104, 128421862, 48425676, 27029214858)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_307_104_52.symm
  | 1, _ => groupStats_223_70_32.symm
  | 2, _ => groupStats_223_70_32.symm
  | 3, _ => groupStats_223_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344733⟩
  | 3 => ⟨239, 75, 34, 3200000, 344795⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 6, 2224142, 2485117, 108642116796, 107249015212, 0⟩, ⟨1, 229, 4, 2485118, 2780975, 18757588996, 18433293194, 0⟩, ⟨1, 233, 4, 2780976, 3159433, 0, 0, 0⟩, ⟨2, 210, 3, 3159434, 3676071, 37468268595, 37252652337, 0⟩, ⟨3, 196, 2, 3676072, 4434613, 125375653080, 125222371380, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (716295, 127559499, 48231378, 26764469417)
  | 1 => (241956, 30951492, 10935056, 4698208944)
  | 2 => (241956, 30951492, 10935056, 4698208944)
  | 3 => (241956, 30951492, 10935056, 4698208944)
  | _ => (716295, 127559499, 48231378, 26764469417)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_306_104_52.symm
  | 1, _ => groupStats_222_70_32.symm
  | 2, _ => groupStats_222_70_32.symm
  | 3, _ => groupStats_222_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344788⟩
  | 3 => ⟨239, 75, 34, 3200000, 102260⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 322, 6, 2355213, 2633461, 17065352011, 15694886970, 0⟩, ⟨1, 234, 4, 2633462, 2972574, 0, 0, 0⟩, ⟨2, 205, 3, 2972575, 3406882, 49218677415, 49005104913, 0⟩, ⟨3, 245, 4, 3406883, 3979751, 0, 0, 0⟩, ⟨1, 218, 2, 3979752, 4434613, 154118000286, 153940193514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (713486, 126699945, 48037080, 26501445893)
  | 1 => (240669, 30665778, 10875403, 4634780436)
  | 2 => (240669, 30665778, 10875403, 4634780436)
  | 3 => (240669, 30665778, 10875403, 4634780436)
  | _ => (713486, 126699945, 48037080, 26501445893)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_305_104_52.symm
  | 1, _ => groupStats_221_70_32.symm
  | 2, _ => groupStats_221_70_32.symm
  | 3, _ => groupStats_221_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 102237⟩
  | 2 => ⟨239, 75, 34, 3200000, 344774⟩
  | 3 => ⟨239, 75, 34, 3200000, 153325⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 230, 4, 2486284, 2755461, 19631183229, 19304489547, 0⟩, ⟨1, 233, 4, 2755462, 3123531, 0, 0, 0⟩, ⟨2, 208, 3, 3123532, 3586097, 32745077415, 32533548669, 0⟩, ⟨3, 242, 4, 3586098, 4197199, 0, 0, 0⟩, ⟨0, 218, 2, 4197200, 4434613, 135676406106, 135503197785, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239382, 30381351, 10815750, 4571922069)
  | 1 => (239382, 30381351, 10815750, 4571922069)
  | 2 => (239382, 30381351, 10815750, 4571922069)
  | 3 => (239382, 30381351, 10815750, 4571922069)
  | _ => (239382, 30381351, 10815750, 4571922069)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_220_70_32.symm
  | 1, _ => groupStats_220_70_32.symm
  | 2, _ => groupStats_220_70_32.symm
  | 3, _ => groupStats_220_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 2080⟩
  | 1 => ⟨239, 75, 34, 3200000, 344802⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344813⟩
  | _ => ⟨239, 75, 34, 3200000, 2080⟩
private def bonds : List AQInterval := [⟨0, 231, 4, 2617355, 3002876, 0, 0, 0⟩, ⟨1, 205, 3, 3002877, 3391974, 49218677415, 49005104913, 0⟩, ⟨2, 230, 3, 3391975, 3910601, 61615393911, 61367132343, 0⟩, ⟨3, 198, 2, 3910602, 4434613, 113020453080, 112868704197, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238095, 30098211, 10756097, 4509631269)
  | 1 => (238095, 30098211, 10756097, 4509631269)
  | 2 => (238095, 30098211, 10756097, 4509631269)
  | 3 => (238095, 30098211, 10756097, 4509631269)
  | _ => (238095, 30098211, 10756097, 4509631269)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_219_70_32.symm
  | 1, _ => groupStats_219_70_32.symm
  | 2, _ => groupStats_219_70_32.symm
  | 3, _ => groupStats_219_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 152519⟩
  | 1 => ⟨239, 75, 34, 3200000, 344748⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344746⟩
  | _ => ⟨323, 109, 54, 4200000, 152519⟩
private def bonds : List AQInterval := [⟨0, 308, 5, 2748426, 3191297, 155472883535, 154379750784, 0⟩, ⟨1, 210, 3, 3191298, 3651774, 37468268595, 37252652337, 0⟩, ⟨2, 237, 3, 3651775, 4243157, 31279389579, 31033171767, 0⟩, ⟨3, 204, 2, 4243158, 4434613, 94204447200, 94052698317, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (705059, 124138137, 47454186, 25722650643)
  | 1 => (236808, 29816358, 10696444, 4447905462)
  | 2 => (236808, 29816358, 10696444, 4447905462)
  | 3 => (236808, 29816358, 10696444, 4447905462)
  | _ => (705059, 124138137, 47454186, 25722650643)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_302_104_52.symm
  | 1, _ => groupStats_218_70_32.symm
  | 2, _ => groupStats_218_70_32.symm
  | 3, _ => groupStats_218_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 228537⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345449⟩
  | 3 => ⟨239, 75, 34, 3200000, 344745⟩
  | _ => ⟨323, 109, 54, 4200000, 228537⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2879497, 3340464, 84686083535, 83599641822, 0⟩, ⟨1, 228, 3, 3340465, 3788412, 56505002610, 56260828554, 0⟩, ⟨2, 175, 2, 3788413, 4418665, 45234920700, 45118426608, 0⟩, ⟨3, 206, 2, 4418666, 4434613, 81849247200, 81699031134, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | 3 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | 3, _ => rank_eq_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (702250, 123289819, 47259888, 25466458607)
  | 1 => (235521, 29535792, 10636791, 4386742074)
  | 2 => (235521, 29535792, 10636791, 4386742074)
  | 3 => (235521, 29535792, 10636791, 4386742074)
  | _ => (702250, 123289819, 47259888, 25466458607)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_301_104_52.symm
  | 1, _ => groupStats_217_70_32.symm
  | 2, _ => groupStats_217_70_32.symm
  | 3, _ => groupStats_217_70_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 5 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345441⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 206, 3, 3010568, 3393740, 35833122916, 35639274962, 0⟩, ⟨1, 230, 3, 3393741, 3851309, 60968993911, 60720812537, 0⟩, ⟨2, 176, 2, 3851310, 4434613, 48182117760, 48064090851, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (176700, 19325755, 7474035, 2484592475)
  | 1 => (234234, 29256513, 10577138, 4326138531)
  | 2 => (234234, 29256513, 10577138, 4326138531)
  | _ => (176700, 19325755, 7474035, 2484592475)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_187_66_29.symm
  | 1, _ => groupStats_216_70_32.symm
  | 2, _ => groupStats_216_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344807⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 210, 3, 3141639, 3617207, 22905119170, 22711387934, 0⟩, ⟨1, 236, 3, 3617208, 4159009, 28280993911, 28036867892, 0⟩, ⟨2, 201, 2, 4159010, 4434613, 85362856020, 85215705588, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (175560, 19112575, 7424380, 2444727815)
  | 1 => (232947, 28978521, 10517485, 4266092259)
  | 2 => (232947, 28978521, 10517485, 4266092259)
  | _ => (175560, 19112575, 7424380, 2444727815)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_186_66_29.symm
  | 1, _ => groupStats_215_70_32.symm
  | 2, _ => groupStats_215_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344779⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 214, 3, 3272710, 3768205, 9948315444, 9754712439, 0⟩, ⟨1, 240, 3, 3768206, 4344055, 14159389579, 13915295717, 0⟩, ⟨2, 204, 2, 4344056, 4434613, 75954853080, 75807702648, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | 2 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | 1, _ => rank_eq_70_32.symm
  | 2, _ => rank_eq_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (174420, 18900535, 7374725, 2405288375)
  | 1 => (231660, 28701816, 10457832, 4206600684)
  | 2 => (231660, 28701816, 10457832, 4206600684)
  | _ => (174420, 18900535, 7374725, 2405288375)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_185_66_29.symm
  | 1, _ => groupStats_214_70_32.symm
  | 2, _ => groupStats_214_70_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 5 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68056⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 68056⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3403781, 3853734, 227654705940, 226801845132, 0⟩, ⟨1, 240, 3, 3853735, 4434613, 13852189579, 13608133829, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_104_52, tailRank_104_52)
  | 1 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_104_52, tailRank_104_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_104_52.symm
  | 1, _ => rank_eq_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (691014, 119924637, 46482696, 24458572553)
  | 1 => (230373, 28426398, 10398179, 4147661232)
  | _ => (691014, 119924637, 46482696, 24458572553)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_297_104_52.symm
  | 1, _ => groupStats_213_70_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 5 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 233, 3, 3534852, 4082597, 43407393911, 43161391273, 0⟩, ⟨0, 246, 3, 4082598, 4434613, 4213776665, 3965789821, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (229086, 28152267, 10338526, 4089271329)
  | _ => (229086, 28152267, 10338526, 4089271329)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_212_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 3665923, 4281609, 31170585260, 30922666303, 0⟩, ⟨0, 247, 3, 4281610, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227799, 27879423, 10278873, 4031428401)
  | _ => (227799, 27879423, 10278873, 4031428401)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_211_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 241, 3, 3796994, 4434613, 14696985260, 14451110059, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226512, 27607866, 10219220, 3974129874)
  | _ => (226512, 27607866, 10219220, 3974129874)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_210_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 3928065, 4434613, 18060176665, 17810472002, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225225, 27337596, 10159567, 3917373174)
  | _ => (225225, 27337596, 10159567, 3917373174)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_209_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 247, 3, 4059136, 4434613, 3528972391, 3279373727, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223938, 27068613, 10099914, 3861155727)
  | _ => (223938, 27068613, 10099914, 3861155727)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_208_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 20443⟩
  | _ => ⟨239, 75, 34, 3200000, 20443⟩
private def bonds : List AQInterval := [⟨0, 243, 3, 4190207, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_70_32, tailRank_70_32)
  | _ => (baseRank_70_32, tailRank_70_32)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (222651, 26800917, 10040261, 3805474959)
  | _ => (222651, 26800917, 10040261, 3805474959)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_207_70_32.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 203, 2, 4321278, 4434613, 59676488239, 59545315469, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_66_29, tailRank_66_29)
  | _ => (baseRank_66_29, tailRank_66_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 5) (b.u - 2)
  | 0, _ => rank_eq_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (165300, 17245255, 6977485, 2104807175)
  | _ => (165300, 17245255, 6977485, 2104807175)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 5) (b.u - 2)
  | 0, _ => groupStats_177_66_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 5 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 5 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 5 - 2 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 5 1481 2030 ≤ 4434613) : HasBook d 5 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R5H2

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece2

section BundlePiece3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R6H1

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344493⟩
  | 3 => ⟨239, 75, 34, 3200000, 344515⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 242, 6, 649259, 1133805, 48933073296, 47761458012, 0⟩, ⟨1, 204, 5, 1133806, 1424288, 1339811635, 947264387, 0⟩, ⟨2, 205, 5, 1424289, 1770162, 0, 0, 0⟩, ⟨3, 204, 4, 1770163, 2263308, 38447241490, 38141343065, 0⟩, ⟨4, 202, 2, 2263309, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_42, tailRank_82_42)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | 4 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_82_42, tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_82_42.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | 4, _ => rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (421596, 67196199, 22460333, 12778662519)
  | 1 => (252229, 33729496, 11286912, 5381897604)
  | 2 => (252229, 33729496, 11286912, 5381897604)
  | 3 => (252229, 33729496, 11286912, 5381897604)
  | 4 => (252229, 33729496, 11286912, 5381897604)
  | _ => (421596, 67196199, 22460333, 12778662519)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_279_82_42.symm
  | 1, _ => groupStats_234_69_33.symm
  | 2, _ => groupStats_234_69_33.symm
  | 3, _ => groupStats_234_69_33.symm
  | 4, _ => groupStats_234_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344493⟩
  | 3 => ⟨239, 75, 34, 3200000, 344526⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 780330, 1278855, 55201475485, 54603741992, 0⟩, ⟨1, 209, 5, 1278856, 1567699, 0, 0, 0⟩, ⟨2, 209, 5, 1567700, 1921312, 0, 0, 0⟩, ⟨3, 207, 4, 1921313, 2395058, 16988047364, 16687143199, 0⟩, ⟨0, 203, 2, 2395059, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250971, 33435124, 11229299, 5313014556)
  | 1 => (250971, 33435124, 11229299, 5313014556)
  | 2 => (250971, 33435124, 11229299, 5313014556)
  | 3 => (250971, 33435124, 11229299, 5313014556)
  | _ => (250971, 33435124, 11229299, 5313014556)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_233_69_33.symm
  | 1, _ => groupStats_233_69_33.symm
  | 2, _ => groupStats_233_69_33.symm
  | 3, _ => groupStats_233_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344488⟩
  | 3 => ⟨239, 75, 34, 3200000, 344534⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 911401, 1345111, 31688111625, 31093295259, 0⟩, ⟨1, 212, 5, 1345112, 1633179, 0, 0, 0⟩, ⟨2, 211, 5, 1633180, 1978084, 0, 0, 0⟩, ⟨3, 208, 4, 1978085, 2379734, 0, 0, 0⟩, ⟨0, 205, 2, 2379735, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (249713, 33142010, 11171686, 5244718994)
  | 1 => (249713, 33142010, 11171686, 5244718994)
  | 2 => (249713, 33142010, 11171686, 5244718994)
  | 3 => (249713, 33142010, 11171686, 5244718994)
  | _ => (249713, 33142010, 11171686, 5244718994)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_232_69_33.symm
  | 1, _ => groupStats_232_69_33.symm
  | 2, _ => groupStats_232_69_33.symm
  | 3, _ => groupStats_232_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229761⟩
  | 2 => ⟨239, 75, 34, 3200000, 102294⟩
  | 3 => ⟨239, 75, 34, 3200000, 344542⟩
  | 4 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 209, 5, 1042472, 1486241, 7534511625, 6942691815, 0⟩, ⟨1, 207, 5, 1486242, 1792527, 0, 0, 0⟩, ⟨2, 215, 5, 1792528, 2124323, 0, 0, 0⟩, ⟨3, 211, 4, 2124324, 2533631, 0, 0, 0⟩, ⟨4, 206, 2, 2533632, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | 4 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | 4, _ => rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248455, 32850154, 11114073, 5177008402)
  | 1 => (248455, 32850154, 11114073, 5177008402)
  | 2 => (248455, 32850154, 11114073, 5177008402)
  | 3 => (248455, 32850154, 11114073, 5177008402)
  | 4 => (248455, 32850154, 11114073, 5177008402)
  | _ => (248455, 32850154, 11114073, 5177008402)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_231_69_33.symm
  | 1, _ => groupStats_231_69_33.symm
  | 2, _ => groupStats_231_69_33.symm
  | 3, _ => groupStats_231_69_33.symm
  | 4, _ => groupStats_231_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 20435⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344516⟩
  | _ => ⟨323, 109, 54, 4200000, 20435⟩
private def bonds : List AQInterval := [⟨0, 291, 7, 1173543, 1634598, 0, 0, 0⟩, ⟨1, 211, 4, 1634599, 1952350, 48360800579, 48037430581, 0⟩, ⟨2, 220, 4, 1952351, 2307831, 36210371750, 35877064048, 0⟩, ⟨3, 216, 4, 2307832, 2768747, 0, 0, 0⟩, ⟨1, 208, 2, 2768748, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726206, 132081300, 48479418, 28390742458)
  | 1 => (247197, 32559556, 11056460, 5109880264)
  | 2 => (247197, 32559556, 11056460, 5109880264)
  | 3 => (247197, 32559556, 11056460, 5109880264)
  | _ => (726206, 132081300, 48479418, 28390742458)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_314_103_53.symm
  | 1, _ => groupStats_230_69_33.symm
  | 2, _ => groupStats_230_69_33.symm
  | 3, _ => groupStats_230_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344506⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1304614, 1713101, 946973412, 0, 0⟩, ⟨1, 214, 4, 1713102, 2031196, 52815183229, 52484372657, 0⟩, ⟨2, 222, 4, 2031197, 2382430, 12827983229, 12502133569, 0⟩, ⟨3, 218, 4, 2382431, 2847274, 0, 0, 0⟩, ⟨1, 209, 2, 2847275, 4434613, 226620385870, 226427861117, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_42, tailRank_87_42)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_87_42, tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_87_42.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (489555, 81306679, 27645173, 16083247559)
  | 1 => (245939, 32270216, 10998847, 5043332064)
  | 2 => (245939, 32270216, 10998847, 5043332064)
  | 3 => (245939, 32270216, 10998847, 5043332064)
  | _ => (489555, 81306679, 27645173, 16083247559)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_290_87_42.symm
  | 1, _ => groupStats_229_69_33.symm
  | 2, _ => groupStats_229_69_33.symm
  | 3, _ => groupStats_229_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344516⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1435685, 1822621, 41588291355, 40901703675, 0⟩, ⟨1, 217, 4, 1822622, 2114073, 31167188996, 30841353628, 0⟩, ⟨2, 217, 4, 2114074, 2443175, 5148012218, 4834623991, 0⟩, ⟨3, 219, 4, 2443176, 2892425, 0, 0, 0⟩, ⟨2, 198, 2, 2892426, 4434613, 113049155780, 112798776596, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_42, tailRank_82_42)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_82_42, tailRank_82_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_82_42.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (411012, 64269723, 21883463, 11969461035)
  | 1 => (244681, 31982134, 10941234, 4977361286)
  | 2 => (244681, 31982134, 10941234, 4977361286)
  | 3 => (244681, 31982134, 10941234, 4977361286)
  | _ => (411012, 64269723, 21883463, 11969461035)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_273_82_42.symm
  | 1, _ => groupStats_228_69_33.symm
  | 2, _ => groupStats_228_69_33.symm
  | 3, _ => groupStats_228_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 6360⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344466⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 6360⟩
private def bonds : List AQInterval := [⟨0, 293, 6, 1566756, 1999136, 189860219640, 187865069938, 0⟩, ⟨1, 221, 4, 1999137, 2311201, 11039188996, 10715850758, 0⟩, ⟨1, 226, 4, 2311202, 2679538, 0, 0, 0⟩, ⟨2, 226, 4, 2679539, 3173217, 0, 0, 0⟩, ⟨3, 212, 2, 3173218, 4434613, 199577188735, 199389156434, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (717938, 129493416, 47913060, 27580729254)
  | 1 => (243423, 31695310, 10883621, 4911965414)
  | 2 => (243423, 31695310, 10883621, 4911965414)
  | 3 => (243423, 31695310, 10883621, 4911965414)
  | _ => (717938, 129493416, 47913060, 27580729254)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_311_103_53.symm
  | 1, _ => groupStats_227_69_33.symm
  | 2, _ => groupStats_227_69_33.symm
  | 3, _ => groupStats_227_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344520⟩
  | 3 => ⟨239, 75, 34, 3200000, 344404⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 297, 6, 1697827, 2131387, 73074204749, 71090094106, 0⟩, ⟨1, 217, 4, 2131388, 2449449, 0, 0, 0⟩, ⟨2, 219, 4, 2449450, 2853681, 0, 0, 0⟩, ⟨3, 232, 4, 2853682, 3339322, 0, 0, 0⟩, ⟨1, 210, 2, 3339323, 4434613, 176169200286, 175988657787, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (715182, 128636300, 47724274, 27314166178)
  | 1 => (242165, 31409744, 10826008, 4847141932)
  | 2 => (242165, 31409744, 10826008, 4847141932)
  | 3 => (242165, 31409744, 10826008, 4847141932)
  | _ => (715182, 128636300, 47724274, 27314166178)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_310_103_53.symm
  | 1, _ => groupStats_226_69_33.symm
  | 2, _ => groupStats_226_69_33.symm
  | 3, _ => groupStats_226_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344532⟩
  | 2 => ⟨239, 75, 34, 3200000, 344514⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 219, 4, 1828898, 2160725, 33327177480, 32996502285, 0⟩, ⟨0, 218, 4, 2160726, 2466469, 0, 0, 0⟩, ⟨1, 219, 4, 2466470, 2842862, 0, 0, 0⟩, ⟨2, 228, 4, 2842863, 3294264, 0, 0, 0⟩, ⟨0, 234, 3, 3294265, 4071672, 34108176665, 33856481047, 0⟩, ⟨0, 243, 3, 4071673, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240907, 31125436, 10768395, 4782888324)
  | 1 => (240907, 31125436, 10768395, 4782888324)
  | 2 => (240907, 31125436, 10768395, 4782888324)
  | _ => (240907, 31125436, 10768395, 4782888324)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_225_69_33.symm
  | 1, _ => groupStats_225_69_33.symm
  | 2, _ => groupStats_225_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344482⟩
  | 2 => ⟨239, 75, 34, 3200000, 344613⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 217, 4, 1959969, 2365286, 13217592488, 12743244633, 0⟩, ⟨0, 228, 4, 2365287, 2704640, 0, 0, 0⟩, ⟨1, 226, 4, 2704641, 3128142, 0, 0, 0⟩, ⟨2, 231, 4, 3128143, 3686666, 0, 0, 0⟩, ⟨0, 213, 2, 3686667, 4434613, 149241203193, 149065155528, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (239649, 30842386, 10710782, 4719202074)
  | 1 => (239649, 30842386, 10710782, 4719202074)
  | 2 => (239649, 30842386, 10710782, 4719202074)
  | _ => (239649, 30842386, 10710782, 4719202074)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_224_69_33.symm
  | 1, _ => groupStats_224_69_33.symm
  | 2, _ => groupStats_224_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 45645⟩
  | 2 => ⟨239, 75, 34, 3200000, 45637⟩
  | 3 => ⟨239, 75, 34, 3200000, 68353⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 2091040, 2504359, 0, 0, 0⟩, ⟨1, 219, 4, 2504360, 2818457, 0, 0, 0⟩, ⟨2, 228, 4, 2818458, 3228899, 0, 0, 0⟩, ⟨3, 228, 4, 3228900, 3802005, 0, 0, 0⟩, ⟨0, 218, 2, 3802006, 4434613, 145557994494, 145378950273, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238391, 30560594, 10653169, 4656080666)
  | 1 => (238391, 30560594, 10653169, 4656080666)
  | 2 => (238391, 30560594, 10653169, 4656080666)
  | 3 => (238391, 30560594, 10653169, 4656080666)
  | _ => (238391, 30560594, 10653169, 4656080666)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_223_69_33.symm
  | 1, _ => groupStats_223_69_33.symm
  | 2, _ => groupStats_223_69_33.symm
  | 3, _ => groupStats_223_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 2222111, 2620855, 76608859730, 75670267963, 0⟩, ⟨1, 211, 3, 2620856, 2964977, 74629824515, 74392098136, 0⟩, ⟨2, 220, 3, 2964978, 3413302, 48591411349, 48351688457, 0⟩, ⟨2, 233, 3, 3413303, 4000593, 8872993911, 8631275697, 0⟩, ⟨2, 218, 2, 4000594, 4434613, 127862000286, 127687450899, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_46, tailRank_94_46)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_94_46, tailRank_94_46)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_94_46.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (557326, 92909929, 33942836, 18315245431)
  | 1 => (237133, 30280060, 10595556, 4593521584)
  | 2 => (237133, 30280060, 10595556, 4593521584)
  | _ => (557326, 92909929, 33942836, 18315245431)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_288_94_46.symm
  | 1, _ => groupStats_222_69_33.symm
  | 2, _ => groupStats_222_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 30470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 345412⟩
  | 4 => ⟨239, 75, 34, 3200000, 345678⟩
  | _ => ⟨323, 109, 54, 4200000, 30470⟩
private def bonds : List AQInterval := [⟨0, 298, 5, 2353182, 2789959, 113321683535, 112232535076, 0⟩, ⟨1, 215, 3, 2789960, 3163013, 60556220120, 60318494932, 0⟩, ⟨2, 226, 3, 3163014, 3675531, 38786598255, 38542893453, 0⟩, ⟨3, 175, 2, 3675532, 4315056, 47529314820, 47410201719, 0⟩, ⟨4, 149, 1, 4315057, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | 4 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | 4, _ => rank_eq_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (235875, 30000784, 10537943, 4531522312)
  | 2 => (235875, 30000784, 10537943, 4531522312)
  | 3 => (235875, 30000784, 10537943, 4531522312)
  | 4 => (235875, 30000784, 10537943, 4531522312)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_305_103_53.symm
  | 1, _ => groupStats_221_69_33.symm
  | 2, _ => groupStats_221_69_33.symm
  | 3, _ => groupStats_221_69_33.symm
  | 4, _ => groupStats_221_69_33.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 1 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344518⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 5, 2484253, 2853472, 0, 0, 0⟩, ⟨1, 217, 3, 2853473, 3225951, 64585011349, 64343304251, 0⟩, ⟨2, 227, 3, 3225952, 3738138, 18473006975, 18235284169, 0⟩, ⟨3, 227, 3, 3738139, 4370921, 0, 0, 0⟩, ⟨1, 223, 2, 4370922, 4434613, 106505197386, 106332146277, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (234617, 29722766, 10480330, 4470080334)
  | 2 => (234617, 29722766, 10480330, 4470080334)
  | 3 => (234617, 29722766, 10480330, 4470080334)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_304_103_53.symm
  | 1, _ => groupStats_220_69_33.symm
  | 2, _ => groupStats_220_69_33.symm
  | 3, _ => groupStats_220_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344539⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2615324, 2922740, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2922741, 3275195, 46457015731, 46219297292, 0⟩, ⟨2, 228, 3, 3275196, 3781949, 20517802610, 20278093216, 0⟩, ⟨3, 227, 3, 3781950, 4409509, 0, 0, 0⟩, ⟨2, 225, 2, 4409510, 4434613, 112162791610, 111986745533, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (233359, 29446006, 10422717, 4409193134)
  | 2 => (233359, 29446006, 10422717, 4409193134)
  | 3 => (233359, 29446006, 10422717, 4409193134)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_303_103_53.symm
  | 1, _ => groupStats_219_69_33.symm
  | 2, _ => groupStats_219_69_33.symm
  | 3, _ => groupStats_219_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344785⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2746395, 3127782, 18057134021, 16917633258, 0⟩, ⟨1, 224, 3, 3127783, 3570369, 34409006975, 34169307109, 0⟩, ⟨1, 236, 3, 3570370, 4093725, 14924180955, 14676568482, 0⟩, ⟨2, 201, 2, 4093726, 4434613, 82089250140, 81940171479, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (232101, 29170504, 10365104, 4348858196)
  | 2 => (232101, 29170504, 10365104, 4348858196)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_302_103_53.symm
  | 1, _ => groupStats_218_69_33.symm
  | 2, _ => groupStats_218_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345435⟩
  | 3 => ⟨239, 75, 34, 3200000, 344763⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2877466, 3264558, 0, 0, 0⟩, ⟨1, 228, 3, 3264559, 3745466, 20335402610, 20095715845, 0⟩, ⟨2, 175, 2, 3745467, 4293863, 47529314820, 47410201719, 0⟩, ⟨3, 204, 2, 4293864, 4434613, 72681247200, 72532168539, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (230843, 28896260, 10307491, 4289073004)
  | 2 => (230843, 28896260, 10307491, 4289073004)
  | 3 => (230843, 28896260, 10307491, 4289073004)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_301_103_53.symm
  | 1, _ => groupStats_217_69_33.symm
  | 2, _ => groupStats_217_69_33.symm
  | 3, _ => groupStats_217_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344559⟩
  | 3 => ⟨239, 75, 34, 3200000, 344756⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 4, 3008537, 3319037, 86305621225, 85668140063, 0⟩, ⟨1, 230, 3, 3319038, 3820792, 24178593911, 23934976846, 0⟩, ⟨2, 227, 3, 3820793, 4364316, 0, 0, 0⟩, ⟨3, 205, 2, 4364317, 4434613, 57935650140, 57789568035, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_42, tailRank_87_42)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | 3 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_87_42, tailRank_87_42)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_87_42.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | 3, _ => rank_eq_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (463841, 74003903, 26158792, 14008899179)
  | 1 => (229585, 28623274, 10249878, 4229835042)
  | 2 => (229585, 28623274, 10249878, 4229835042)
  | 3 => (229585, 28623274, 10249878, 4229835042)
  | _ => (463841, 74003903, 26158792, 14008899179)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_277_87_42.symm
  | 1, _ => groupStats_216_69_33.symm
  | 2, _ => groupStats_216_69_33.symm
  | 3, _ => groupStats_216_69_33.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 1 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344797⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 302, 4, 3139608, 3608818, 229795329666, 228455472942, 0⟩, ⟨1, 235, 3, 3608819, 4129264, 0, 0, 0⟩, ⟨2, 201, 2, 4129265, 4434613, 64674856020, 64530272193, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (684866, 119389920, 45647628, 24493717118)
  | 1 => (228327, 28351546, 10192265, 4171141794)
  | 2 => (228327, 28351546, 10192265, 4171141794)
  | _ => (684866, 119389920, 45647628, 24493717118)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_299_103_53.symm
  | 1, _ => groupStats_215_69_33.symm
  | 2, _ => groupStats_215_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229882⟩
  | 2 => ⟨239, 75, 34, 3200000, 344787⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 229, 3, 3270679, 3822103, 21717798255, 21476211051, 0⟩, ⟨1, 202, 2, 3822104, 4277689, 102172441320, 102017369547, 0⟩, ⟨2, 203, 2, 4277690, 4434613, 70012450140, 69864869757, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | 2 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | 2, _ => rank_eq_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227069, 28081076, 10134652, 4112990744)
  | 1 => (227069, 28081076, 10134652, 4112990744)
  | 2 => (227069, 28081076, 10134652, 4112990744)
  | _ => (227069, 28081076, 10134652, 4112990744)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_214_69_33.symm
  | 1, _ => groupStats_214_69_33.symm
  | 2, _ => groupStats_214_69_33.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 1 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344560⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3401750, 4003407, 30408976665, 30157739979, 0⟩, ⟨1, 230, 3, 4003408, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225811, 27811864, 10077039, 4055379376)
  | 1 => (225811, 27811864, 10077039, 4055379376)
  | _ => (225811, 27811864, 10077039, 4055379376)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_213_69_33.symm
  | 1, _ => groupStats_213_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229762⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 237, 3, 3532821, 4151695, 14306576665, 14057337683, 0⟩, ⟨1, 235, 3, 4151696, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224553, 27543910, 10019426, 3998305174)
  | 1 => (224553, 27543910, 10019426, 3998305174)
  | _ => (224553, 27543910, 10019426, 3998305174)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_212_69_33.symm
  | 1, _ => groupStats_212_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 45633⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 3663892, 4230417, 0, 0, 0⟩, ⟨1, 237, 3, 4230418, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_33, tailRank_69_33)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_69_33, tailRank_69_33)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_69_33.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223295, 27277214, 9961813, 3941765622)
  | 1 => (223295, 27277214, 9961813, 3941765622)
  | _ => (223295, 27277214, 9961813, 3941765622)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_211_69_33.symm
  | 1, _ => groupStats_211_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 316, 4, 3794963, 4204778, 0, 0, 0⟩, ⟨1, 213, 2, 4204779, 4434613, 96700420744, 96537859169, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671086, 115297260, 44703698, 23278169538)
  | 1 => (222037, 27011776, 9904200, 3885758204)
  | _ => (671086, 115297260, 44703698, 23278169538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_294_103_53.symm
  | 1, _ => groupStats_210_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 228661⟩
  | 1 => ⟨323, 109, 54, 4200000, 228775⟩
  | _ => ⟨323, 109, 54, 4200000, 228661⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 3926034, 4149164, 0, 0, 0⟩, ⟨1, 290, 3, 4149165, 4434613, 290726670836, 290092111991, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_103_53, tailRank_103_53)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_103_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (668330, 114486996, 44514912, 23039951922)
  | 1 => (668330, 114486996, 44514912, 23039951922)
  | _ => (668330, 114486996, 44514912, 23039951922)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_293_103_53.symm
  | 1, _ => groupStats_293_103_53.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 342715⟩
  | 1 => ⟨239, 75, 34, 3200000, 229970⟩
  | _ => ⟨323, 109, 54, 4200000, 342715⟩
private def bonds : List AQInterval := [⟨0, 319, 4, 4057105, 4403382, 0, 0, 0⟩, ⟨1, 204, 2, 4403383, 4434613, 55266853080, 55122269253, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_53, tailRank_103_53)
  | 1 => (baseRank_69_33, tailRank_69_33)
  | _ => (baseRank_103_53, tailRank_103_53)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_103_53.symm
  | 1, _ => rank_eq_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665574, 113679488, 44326126, 22803352078)
  | 1 => (219521, 26484674, 9788974, 3775329706)
  | _ => (665574, 113679488, 44326126, 22803352078)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_292_103_53.symm
  | 1, _ => groupStats_208_69_33.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 1 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 200, 2, 4188176, 4434613, 51964490778, 51835282761, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (163494, 17102886, 6829610, 2096802924)
  | _ => (163494, 17102886, 6829610, 2096802924)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_178_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 204, 2, 4319247, 4434613, 45308485711, 45178091855, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_30, tailRank_65_30)
  | _ => (baseRank_65_30, tailRank_65_30)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 1)
  | 0, _ => rank_eq_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162378, 16904238, 6781560, 2061443580)
  | _ => (162378, 16904238, 6781560, 2061443580)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 1)
  | 0, _ => groupStats_177_65_30.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 6 1 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 1 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 6 - 1 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 6 1481 2030 ≤ 4434613) : HasBook d 6 1 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R6H1

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece3

section BundlePiece4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R6H2

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344490⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 257, 7, 518188, 1017843, 17871202314, 16281903330, 0⟩, ⟨1, 200, 5, 1017844, 1313367, 16136604361, 15739333607, 0⟩, ⟨2, 202, 5, 1313368, 1639243, 0, 0, 0⟩, ⟨3, 190, 3, 1639244, 2379900, 22875634369, 22518265325, 0⟩, ⟨3, 227, 2, 2379901, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_41, tailRank_87_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_87_41, tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_87_41.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500409, 84617813, 28244503, 17070970063)
  | 1 => (252681, 33916520, 11290125, 5434008778)
  | 2 => (252681, 33916520, 11290125, 5434008778)
  | 3 => (252681, 33916520, 11290125, 5434008778)
  | _ => (500409, 84617813, 28244503, 17070970063)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_296_87_41.symm
  | 1, _ => groupStats_235_69_32.symm
  | 2, _ => groupStats_235_69_32.symm
  | 3, _ => groupStats_235_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344504⟩
  | 3 => ⟨239, 75, 34, 3200000, 344494⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 197, 5, 649259, 1133805, 61797228636, 61198676857, 0⟩, ⟨1, 205, 5, 1133806, 1438104, 0, 0, 0⟩, ⟨2, 205, 5, 1438105, 1782365, 0, 0, 0⟩, ⟨3, 205, 4, 1782366, 2291254, 31890435621, 31583020656, 0⟩, ⟨0, 202, 2, 2291255, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251427, 33621830, 11232782, 5364756628)
  | 1 => (251427, 33621830, 11232782, 5364756628)
  | 2 => (251427, 33621830, 11232782, 5364756628)
  | 3 => (251427, 33621830, 11232782, 5364756628)
  | _ => (251427, 33621830, 11232782, 5364756628)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_234_69_32.symm
  | 1, _ => groupStats_234_69_32.symm
  | 2, _ => groupStats_234_69_32.symm
  | 3, _ => groupStats_234_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344476⟩
  | 3 => ⟨239, 75, 34, 3200000, 344514⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 780330, 1278855, 39881911212, 39286078303, 0⟩, ⟨1, 210, 5, 1278856, 1582925, 0, 0, 0⟩, ⟨2, 210, 5, 1582926, 1947964, 0, 0, 0⟩, ⟨3, 208, 4, 1947965, 2449641, 10543241490, 10240804905, 0⟩, ⟨0, 203, 2, 2449642, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250173, 33328394, 11175439, 5296092604)
  | 1 => (250173, 33328394, 11175439, 5296092604)
  | 2 => (250173, 33328394, 11175439, 5296092604)
  | 3 => (250173, 33328394, 11175439, 5296092604)
  | _ => (250173, 33328394, 11175439, 5296092604)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_233_69_32.symm
  | 1, _ => groupStats_233_69_32.symm
  | 2, _ => groupStats_233_69_32.symm
  | 3, _ => groupStats_233_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 229755⟩
  | 3 => ⟨239, 75, 34, 3200000, 344705⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 207, 5, 911401, 1345111, 16443311625, 15850386567, 0⟩, ⟨1, 212, 5, 1345112, 1618499, 0, 0, 0⟩, ⟨2, 211, 5, 1618500, 1970014, 0, 0, 0⟩, ⟨3, 213, 5, 1970015, 2364728, 0, 0, 0⟩, ⟨1, 195, 2, 2364729, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248919, 33036212, 11118096, 5228014198)
  | 1 => (248919, 33036212, 11118096, 5228014198)
  | 2 => (248919, 33036212, 11118096, 5228014198)
  | 3 => (248919, 33036212, 11118096, 5228014198)
  | _ => (248919, 33036212, 11118096, 5228014198)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_232_69_32.symm
  | 1, _ => groupStats_232_69_32.symm
  | 2, _ => groupStats_232_69_32.symm
  | 3, _ => groupStats_232_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 344507⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 210, 5, 1042472, 1507873, 0, 0, 0⟩, ⟨1, 207, 4, 1507874, 1816032, 60136800579, 59811969621, 0⟩, ⟨0, 216, 4, 1816033, 2160891, 21551194780, 21228848645, 0⟩, ⟨2, 213, 4, 2160892, 2606676, 0, 0, 0⟩, ⟨1, 206, 2, 2606677, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247665, 32745284, 11060753, 5160518902)
  | 1 => (247665, 32745284, 11060753, 5160518902)
  | 2 => (247665, 32745284, 11060753, 5160518902)
  | _ => (247665, 32745284, 11060753, 5160518902)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_231_69_32.symm
  | 1, _ => groupStats_231_69_32.symm
  | 2, _ => groupStats_231_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13765⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344501⟩
  | _ => ⟨323, 109, 54, 4200000, 13765⟩
private def bonds : List AQInterval := [⟨0, 292, 7, 1173543, 1642451, 0, 0, 0⟩, ⟨1, 212, 4, 1642452, 1970124, 41522394780, 41197570968, 0⟩, ⟨2, 221, 4, 1970125, 2330491, 3007188996, 2684847228, 0⟩, ⟨3, 217, 4, 2330492, 2806313, 0, 0, 0⟩, ⟨1, 208, 2, 2806314, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726206, 132081300, 48479418, 28390742458)
  | 1 => (246411, 32455610, 11003410, 5093604208)
  | 2 => (246411, 32455610, 11003410, 5093604208)
  | 3 => (246411, 32455610, 11003410, 5093604208)
  | _ => (726206, 132081300, 48479418, 28390742458)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_314_103_52.symm
  | 1, _ => groupStats_230_69_32.symm
  | 2, _ => groupStats_230_69_32.symm
  | 3, _ => groupStats_230_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344510⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 273, 6, 1304614, 1641829, 0, 0, 0⟩, ⟨1, 212, 4, 1641830, 1960956, 41439194780, 41114381290, 0⟩, ⟨2, 220, 4, 1960957, 2299695, 27471171750, 27138948255, 0⟩, ⟨3, 216, 4, 2299696, 2727413, 0, 0, 0⟩, ⟨2, 208, 2, 2727414, 4405549, 218834788735, 218644367288, 0⟩, ⟨2, 266, 3, 4405550, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_41, tailRank_87_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_87_41, tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_87_41.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (488565, 81141599, 27560533, 16050666709)
  | 1 => (245157, 32167190, 10946067, 5027267608)
  | 2 => (245157, 32167190, 10946067, 5027267608)
  | 3 => (245157, 32167190, 10946067, 5027267608)
  | _ => (488565, 81141599, 27560533, 16050666709)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_290_87_41.symm
  | 1, _ => groupStats_229_69_32.symm
  | 2, _ => groupStats_229_69_32.symm
  | 3, _ => groupStats_229_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344501⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1435685, 1822621, 41588291355, 40901703675, 0⟩, ⟨1, 216, 4, 1822622, 2120264, 21375194780, 21052870480, 0⟩, ⟨1, 220, 4, 2120265, 2464103, 1394394780, 1074549348, 0⟩, ⟨2, 220, 4, 2464104, 2927452, 0, 0, 0⟩, ⟨3, 176, 1, 2927453, 4434613, 298550219925, 298441691241, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_41, tailRank_82_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_82_41, tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_82_41.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (411012, 64269723, 21883463, 11969461035)
  | 1 => (243903, 31880024, 10888724, 4961506594)
  | 2 => (243903, 31880024, 10888724, 4961506594)
  | 3 => (243903, 31880024, 10888724, 4961506594)
  | _ => (411012, 64269723, 21883463, 11969461035)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_273_82_41.symm
  | 1, _ => groupStats_228_69_32.symm
  | 2, _ => groupStats_228_69_32.symm
  | 3, _ => groupStats_228_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 6360⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344464⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨323, 109, 54, 4200000, 6360⟩
private def bonds : List AQInterval := [⟨0, 293, 6, 1566756, 1999136, 189860219640, 187865069938, 0⟩, ⟨1, 221, 4, 1999137, 2312016, 2751188996, 2428878988, 0⟩, ⟨1, 226, 4, 2312017, 2676255, 0, 0, 0⟩, ⟨2, 226, 4, 2676256, 3167880, 0, 0, 0⟩, ⟨3, 212, 2, 3167881, 4434613, 194757988735, 194570554316, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (717938, 129493416, 47913060, 27580729254)
  | 1 => (242649, 31594112, 10831381, 4896318658)
  | 2 => (242649, 31594112, 10831381, 4896318658)
  | 3 => (242649, 31594112, 10831381, 4896318658)
  | _ => (717938, 129493416, 47913060, 27580729254)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_311_103_52.symm
  | 1, _ => groupStats_227_69_32.symm
  | 2, _ => groupStats_227_69_32.symm
  | 3, _ => groupStats_227_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344516⟩
  | 3 => ⟨239, 75, 34, 3200000, 344401⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 297, 6, 1697827, 2131387, 73074204749, 71090094106, 0⟩, ⟨1, 220, 4, 2131388, 2442682, 1195994780, 876173962, 0⟩, ⟨2, 219, 4, 2442683, 2848970, 0, 0, 0⟩, ⟨3, 232, 4, 2848971, 3341151, 0, 0, 0⟩, ⟨1, 210, 2, 3341152, 4434613, 171542000286, 171362031849, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (715182, 128636300, 47724274, 27314166178)
  | 1 => (241395, 31309454, 10774038, 4831701292)
  | 2 => (241395, 31309454, 10774038, 4831701292)
  | 3 => (241395, 31309454, 10774038, 4831701292)
  | _ => (715182, 128636300, 47724274, 27314166178)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_310_103_52.symm
  | 1, _ => groupStats_226_69_32.symm
  | 2, _ => groupStats_226_69_32.symm
  | 3, _ => groupStats_226_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344510⟩
  | 2 => ⟨239, 75, 34, 3200000, 45623⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 221, 4, 1828898, 2201641, 27461566041, 27127077264, 0⟩, ⟨0, 223, 4, 2201642, 2522971, 0, 0, 0⟩, ⟨1, 221, 4, 2522972, 2921672, 0, 0, 0⟩, ⟨2, 234, 4, 2921673, 3431443, 0, 0, 0⟩, ⟨0, 194, 1, 3431444, 4434613, 324598197969, 324477721173, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240141, 31026050, 10716695, 4767651988)
  | 1 => (240141, 31026050, 10716695, 4767651988)
  | 2 => (240141, 31026050, 10716695, 4767651988)
  | _ => (240141, 31026050, 10716695, 4767651988)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_225_69_32.symm
  | 1, _ => groupStats_225_69_32.symm
  | 2, _ => groupStats_225_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153233⟩
  | 2 => ⟨239, 75, 34, 3200000, 153277⟩
  | 3 => ⟨239, 75, 34, 3200000, 45653⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 218, 4, 1959969, 2374296, 5928311522, 5454867993, 0⟩, ⟨1, 222, 4, 2374297, 2705649, 0, 0, 0⟩, ⟨2, 226, 4, 2705650, 3129511, 0, 0, 0⟩, ⟨3, 231, 4, 3129512, 3691354, 0, 0, 0⟩, ⟨0, 213, 2, 3691355, 4434613, 144729203193, 144553715298, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238887, 30743900, 10659352, 4704168238)
  | 1 => (238887, 30743900, 10659352, 4704168238)
  | 2 => (238887, 30743900, 10659352, 4704168238)
  | 3 => (238887, 30743900, 10659352, 4704168238)
  | _ => (238887, 30743900, 10659352, 4704168238)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_224_69_32.symm
  | 1, _ => groupStats_224_69_32.symm
  | 2, _ => groupStats_224_69_32.symm
  | 3, _ => groupStats_224_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 287, 5, 2091040, 2492842, 15472344510, 14336795088, 0⟩, ⟨1, 207, 3, 2492843, 2810932, 78276975048, 77912732775, 0⟩, ⟨1, 216, 3, 2810933, 3228899, 56479415731, 56240453888, 0⟩, ⟨2, 228, 3, 3228900, 3807186, 14492202610, 14253240767, 0⟩, ⟨2, 218, 2, 3807187, 4434613, 140969194494, 140790719571, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_41, tailRank_87_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_87_41, tailRank_87_41)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_87_41.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (476721, 77736449, 26876563, 15071651539)
  | 1 => (237633, 30463004, 10602009, 4641247534)
  | 2 => (237633, 30463004, 10602009, 4641247534)
  | _ => (476721, 77736449, 26876563, 15071651539)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_284_87_41.symm
  | 1, _ => groupStats_223_69_32.symm
  | 2, _ => groupStats_223_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 345430⟩
  | 4 => ⟨239, 75, 34, 3200000, 345607⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 293, 5, 2222111, 2636715, 66730459730, 65793093502, 0⟩, ⟨1, 211, 3, 2636716, 2995210, 68537024515, 68300054024, 0⟩, ⟨2, 221, 3, 2995211, 3462108, 44482606975, 44241657353, 0⟩, ⟨3, 172, 2, 3462109, 4061889, 53884517760, 53765783397, 0⟩, ⟨4, 150, 1, 4061890, 4434613, 144211066965, 144140360868, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_45, tailRank_94_45)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | 4 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_94_45, tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_94_45.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | 4, _ => rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (556600, 92788325, 33875320, 18291333625)
  | 1 => (236379, 30183362, 10544666, 4578887368)
  | 2 => (236379, 30183362, 10544666, 4578887368)
  | 3 => (236379, 30183362, 10544666, 4578887368)
  | 4 => (236379, 30183362, 10544666, 4578887368)
  | _ => (556600, 92788325, 33875320, 18291333625)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_288_94_45.symm
  | 1, _ => groupStats_222_69_32.symm
  | 2, _ => groupStats_222_69_32.symm
  | 3, _ => groupStats_222_69_32.symm
  | 4, _ => groupStats_222_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 30470⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344518⟩
  | _ => ⟨323, 109, 54, 4200000, 30470⟩
private def bonds : List AQInterval := [⟨0, 298, 5, 2353182, 2790069, 113321683535, 112232535076, 0⟩, ⟨1, 215, 3, 2790070, 3163013, 54463420120, 54226450820, 0⟩, ⟨2, 226, 3, 3163014, 3679367, 32540198255, 32297268397, 0⟩, ⟨3, 226, 3, 3679368, 4315922, 0, 0, 0⟩, ⟨1, 221, 2, 4315923, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (235125, 29904974, 10487323, 4517085232)
  | 2 => (235125, 29904974, 10487323, 4517085232)
  | 3 => (235125, 29904974, 10487323, 4517085232)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_305_103_52.symm
  | 1, _ => groupStats_221_69_32.symm
  | 2, _ => groupStats_221_69_32.symm
  | 3, _ => groupStats_221_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 68029⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 345429⟩
  | 4 => ⟨239, 75, 34, 3200000, 344899⟩
  | _ => ⟨323, 109, 54, 4200000, 68029⟩
private def bonds : List AQInterval := [⟨0, 300, 5, 2484253, 2788356, 121284853339, 120182964356, 0⟩, ⟨1, 215, 3, 2788357, 3147746, 54444220120, 54207253202, 0⟩, ⟨2, 225, 3, 3147747, 3637632, 30425002610, 30184064104, 0⟩, ⟨3, 174, 2, 3637633, 4225426, 41846117760, 41728876911, 0⟩, ⟨4, 175, 1, 4225427, 4434613, 215798231685, 215704638141, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | 4 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | 4, _ => rank_eq_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (233871, 29627840, 10429980, 4455838618)
  | 2 => (233871, 29627840, 10429980, 4455838618)
  | 3 => (233871, 29627840, 10429980, 4455838618)
  | 4 => (233871, 29627840, 10429980, 4455838618)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_304_103_52.symm
  | 1, _ => groupStats_220_69_32.symm
  | 2, _ => groupStats_220_69_32.symm
  | 3, _ => groupStats_220_69_32.symm
  | 4, _ => groupStats_220_69_32.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 2 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344539⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2615324, 2922740, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2922741, 3275195, 40364215731, 40127253180, 0⟩, ⟨2, 228, 3, 3275196, 3781880, 14373802610, 14134855456, 0⟩, ⟨3, 227, 3, 3781881, 4409449, 0, 0, 0⟩, ⟨2, 225, 2, 4409450, 4434613, 107650791610, 107475305303, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (232617, 29351960, 10372637, 4395145018)
  | 2 => (232617, 29351960, 10372637, 4395145018)
  | 3 => (232617, 29351960, 10372637, 4395145018)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_303_103_52.symm
  | 1, _ => groupStats_219_69_32.symm
  | 2, _ => groupStats_219_69_32.symm
  | 3, _ => groupStats_219_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345438⟩
  | 3 => ⟨239, 75, 34, 3200000, 344785⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2746395, 3127782, 18057134021, 16917633258, 0⟩, ⟨1, 224, 3, 3127783, 3573567, 28265006975, 28026069349, 0⟩, ⟨2, 173, 2, 3573568, 4091798, 56514914820, 56394686943, 0⟩, ⟨3, 201, 2, 4091799, 4434613, 78268450140, 78119845497, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (231363, 29077334, 10315294, 4335001924)
  | 2 => (231363, 29077334, 10315294, 4335001924)
  | 3 => (231363, 29077334, 10315294, 4335001924)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_302_103_52.symm
  | 1, _ => groupStats_218_69_32.symm
  | 2, _ => groupStats_218_69_32.symm
  | 3, _ => groupStats_218_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344554⟩
  | 3 => ⟨239, 75, 34, 3200000, 344761⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2877466, 3264558, 0, 0, 0⟩, ⟨1, 228, 3, 3264559, 3752527, 14191402610, 13952478085, 0⟩, ⟨2, 226, 3, 3752528, 4287903, 0, 0, 0⟩, ⟨3, 204, 2, 4287904, 4434613, 68860447200, 68711842557, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | 3 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | 3, _ => rank_eq_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (230109, 28803962, 10257951, 4275406828)
  | 2 => (230109, 28803962, 10257951, 4275406828)
  | 3 => (230109, 28803962, 10257951, 4275406828)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_301_103_52.symm
  | 1, _ => groupStats_217_69_32.symm
  | 2, _ => groupStats_217_69_32.symm
  | 3, _ => groupStats_217_69_32.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 2 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344531⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 292, 4, 3008537, 3369933, 139786972583, 139044145486, 0⟩, ⟨1, 232, 3, 3369934, 3883591, 21784985260, 21538230704, 0⟩, ⟨2, 229, 3, 3883592, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_45, tailRank_94_45)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_94_45, tailRank_94_45)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_94_45.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (542800, 88848425, 33013510, 17166451925)
  | 1 => (228855, 28531844, 10200608, 4216357222)
  | 2 => (228855, 28531844, 10200608, 4216357222)
  | _ => (542800, 88848425, 33013510, 17166451925)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_282_94_45.symm
  | 1, _ => groupStats_216_69_32.symm
  | 2, _ => groupStats_216_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344793⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 227, 3, 3139608, 3637286, 33416993911, 33172230707, 0⟩, ⟨0, 238, 3, 3637287, 4116358, 0, 0, 0⟩, ⟨1, 201, 2, 4116359, 4434613, 78268450140, 78119845497, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227601, 28260980, 10143265, 4157850598)
  | 1 => (227601, 28260980, 10143265, 4157850598)
  | _ => (227601, 28260980, 10143265, 4157850598)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_215_69_32.symm
  | 1, _ => groupStats_215_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344564⟩
  | 2 => ⟨239, 75, 34, 3200000, 344762⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3270679, 3832463, 21004185260, 20757527572, 0⟩, ⟨1, 227, 3, 3832464, 4291620, 0, 0, 0⟩, ⟨2, 204, 2, 4291621, 4434613, 68860447200, 68711842557, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | 2 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | 2, _ => rank_eq_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226347, 27991370, 10085922, 4099884448)
  | 1 => (226347, 27991370, 10085922, 4099884448)
  | 2 => (226347, 27991370, 10085922, 4099884448)
  | _ => (226347, 27991370, 10085922, 4099884448)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_214_69_32.symm
  | 1, _ => groupStats_214_69_32.symm
  | 2, _ => groupStats_214_69_32.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 2 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344532⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3401750, 4005273, 21959182380, 21601927033, 0⟩, ⟨1, 231, 3, 4005274, 4365212, 0, 0, 0⟩, ⟨0, 241, 3, 4365213, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225093, 27723014, 10028579, 4042456264)
  | 1 => (225093, 27723014, 10028579, 4042456264)
  | _ => (225093, 27723014, 10028579, 4042456264)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_213_69_32.symm
  | 1, _ => groupStats_213_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 102282⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 238, 3, 3532821, 4156173, 7458306975, 7102850643, 0⟩, ⟨1, 236, 3, 4156174, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_32, tailRank_69_32)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_69_32, tailRank_69_32)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_69_32.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (223839, 27455912, 9971236, 3985563538)
  | 1 => (223839, 27455912, 9971236, 3985563538)
  | _ => (223839, 27455912, 9971236, 3985563538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_212_69_32.symm
  | 1, _ => groupStats_212_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 315, 4, 3663892, 4196572, 1033451699, 0, 0⟩, ⟨1, 216, 2, 4196573, 4434613, 100454011949, 100287493078, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673842, 116110280, 44892484, 23518010438)
  | 1 => (222585, 27190064, 9913893, 3929203762)
  | _ => (673842, 116110280, 44892484, 23518010438)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_295_103_52.symm
  | 1, _ => groupStats_211_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 3794963, 4150852, 0, 0, 0⟩, ⟨1, 212, 2, 4150853, 4434613, 89903623681, 89743071323, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671086, 115297260, 44703698, 23278169538)
  | 1 => (221331, 26925470, 9856550, 3873374428)
  | _ => (671086, 115297260, 44703698, 23278169538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_294_103_52.symm
  | 1, _ => groupStats_210_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 6321⟩
  | 1 => ⟨239, 75, 34, 3200000, 30547⟩
  | _ => ⟨284, 88, 43, 2000000, 6321⟩
private def bonds : List AQInterval := [⟨0, 266, 3, 3926034, 4191122, 49599040680, 49208345040, 0⟩, ⟨1, 205, 2, 4191123, 4434613, 71490844260, 71340746103, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_41, tailRank_82_41)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_82_41, tailRank_82_41)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_82_41.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (377496, 55421499, 20056708, 9632524419)
  | 1 => (220077, 26662130, 9799207, 3818073028)
  | _ => (377496, 55421499, 20056708, 9632524419)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_254_82_41.symm
  | 1, _ => groupStats_209_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 342715⟩
  | 1 => ⟨239, 75, 34, 3200000, 229950⟩
  | _ => ⟨323, 109, 54, 4200000, 342715⟩
private def bonds : List AQInterval := [⟨0, 319, 4, 4057105, 4403382, 0, 0, 0⟩, ⟨1, 205, 2, 4403383, 4434613, 54191650140, 54046032525, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | 1 => (baseRank_69_32, tailRank_69_32)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | 1, _ => rank_eq_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (665574, 113679488, 44326126, 22803352078)
  | 1 => (218823, 26400044, 9741864, 3763297054)
  | _ => (665574, 113679488, 44326126, 22803352078)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_292_103_52.symm
  | 1, _ => groupStats_208_69_32.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 2 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 201, 2, 4188176, 4434613, 48332488239, 48202722834, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_29, tailRank_65_29)
  | _ => (baseRank_65_29, tailRank_65_29)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_65_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162615, 17010380, 6774690, 2085494270)
  | _ => (162615, 17010380, 6774690, 2085494270)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_178_65_29.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 298, 3, 4319247, 4434613, 280398824866, 279746992154, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_52, tailRank_103_52)
  | _ => (baseRank_103_52, tailRank_103_52)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 2)
  | 0, _ => rank_eq_103_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (660062, 112072740, 43948554, 22334983658)
  | _ => (660062, 112072740, 43948554, 22334983658)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 2)
  | 0, _ => groupStats_290_103_52.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 6 2 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 2 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 6 - 2 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 6 1481 2030 ≤ 4434613) : HasBook d 6 2 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R6H2

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece4

section BundlePiece5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.UpperLow7040

namespace R6H3

namespace p3
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 344509⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 252, 7, 387117, 920714, 29314402314, 27723683658, 0⟩, ⟨1, 198, 5, 920715, 1229945, 0, 0, 0⟩, ⟨2, 199, 5, 1229946, 1559501, 0, 0, 0⟩, ⟨1, 185, 1, 1559502, 4434613, 414553395085, 414420613274, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_40, tailRank_87_40)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_87_40, tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_87_40.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (500856, 84944128, 28229484, 17192593304)
  | 1 => (252720, 34048144, 11266688, 5477474912)
  | 2 => (252720, 34048144, 11266688, 5477474912)
  | _ => (500856, 84944128, 28229484, 17192593304)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 3) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_297_87_40.symm
  | 1, _ => groupStats_236_69_31.symm
  | 2, _ => groupStats_236_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 3 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 3 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p3

namespace p4
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344515⟩
  | 3 => ⟨239, 75, 34, 3200000, 344513⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 192, 5, 518188, 971854, 61304949979, 60706459274, 0⟩, ⟨1, 199, 5, 971855, 1272320, 149411635, 0, 0⟩, ⟨2, 200, 5, 1272321, 1587638, 0, 0, 0⟩, ⟨3, 200, 4, 1587639, 2060354, 38815241490, 38509297410, 0⟩, ⟨0, 200, 2, 2060355, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (251472, 33753616, 11209744, 5407966304)
  | 1 => (251472, 33753616, 11209744, 5407966304)
  | 2 => (251472, 33753616, 11209744, 5407966304)
  | 3 => (251472, 33753616, 11209744, 5407966304)
  | _ => (251472, 33753616, 11209744, 5407966304)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 4) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_235_69_31.symm
  | 1, _ => groupStats_235_69_31.symm
  | 2, _ => groupStats_235_69_31.symm
  | 3, _ => groupStats_235_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 4 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 4 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p4

namespace p5
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344478⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 198, 5, 649259, 1143875, 40557244916, 39961328223, 0⟩, ⟨1, 205, 5, 1143876, 1442914, 0, 0, 0⟩, ⟨2, 206, 5, 1442915, 1797885, 0, 0, 0⟩, ⟨0, 192, 3, 1797886, 2460861, 0, 0, 0⟩, ⟨0, 202, 2, 2460862, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (250224, 33460336, 11152800, 5339045504)
  | 1 => (250224, 33460336, 11152800, 5339045504)
  | 2 => (250224, 33460336, 11152800, 5339045504)
  | _ => (250224, 33460336, 11152800, 5339045504)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 5) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_234_69_31.symm
  | 1, _ => groupStats_234_69_31.symm
  | 2, _ => groupStats_234_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 5 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 5 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p5

namespace p6
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 229757⟩
  | 3 => ⟨239, 75, 34, 3200000, 344521⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 202, 5, 780330, 1278632, 16913003852, 16320020522, 0⟩, ⟨1, 210, 5, 1278633, 1551470, 0, 0, 0⟩, ⟨2, 209, 5, 1551471, 1913014, 0, 0, 0⟩, ⟨3, 207, 4, 1913015, 2386289, 0, 0, 0⟩, ⟨0, 203, 2, 2386290, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (248976, 33168304, 11095856, 5270710016)
  | 1 => (248976, 33168304, 11095856, 5270710016)
  | 2 => (248976, 33168304, 11095856, 5270710016)
  | 3 => (248976, 33168304, 11095856, 5270710016)
  | _ => (248976, 33168304, 11095856, 5270710016)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 6) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_233_69_31.symm
  | 1, _ => groupStats_233_69_31.symm
  | 2, _ => groupStats_233_69_31.symm
  | 3, _ => groupStats_233_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 6 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 6 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p6

namespace p7
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 13742⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 344524⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 205, 5, 911401, 1374377, 0, 0, 0⟩, ⟨1, 203, 5, 1374378, 1658984, 0, 0, 0⟩, ⟨2, 212, 4, 1658985, 2006835, 29087194780, 28763913710, 0⟩, ⟨3, 209, 4, 2006836, 2435745, 0, 0, 0⟩, ⟨2, 205, 2, 2435746, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (247728, 32877520, 11038912, 5202957344)
  | 1 => (247728, 32877520, 11038912, 5202957344)
  | 2 => (247728, 32877520, 11038912, 5202957344)
  | 3 => (247728, 32877520, 11038912, 5202957344)
  | _ => (247728, 32877520, 11038912, 5202957344)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 7) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_232_69_31.symm
  | 1, _ => groupStats_232_69_31.symm
  | 2, _ => groupStats_232_69_31.symm
  | 3, _ => groupStats_232_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 7 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 7 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p7

namespace p8
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 13767⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344496⟩
  | _ => ⟨323, 109, 54, 4200000, 13767⟩
private def bonds : List AQInterval := [⟨0, 285, 7, 1042472, 1516416, 89353389580, 87038206268, 0⟩, ⟨1, 208, 4, 1516417, 1828570, 48962394780, 48636647943, 0⟩, ⟨2, 217, 4, 1828571, 2187894, 10543188996, 10219912293, 0⟩, ⟨3, 214, 4, 2187895, 2647481, 0, 0, 0⟩, ⟨1, 206, 2, 2647482, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (728962, 132949440, 48668204, 28664206558)
  | 1 => (246480, 32587984, 10981968, 5135784992)
  | 2 => (246480, 32587984, 10981968, 5135784992)
  | 3 => (246480, 32587984, 10981968, 5135784992)
  | _ => (728962, 132949440, 48668204, 28664206558)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 8) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_315_103_51.symm
  | 1, _ => groupStats_231_69_31.symm
  | 2, _ => groupStats_231_69_31.symm
  | 3, _ => groupStats_231_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 8 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 8 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p8

namespace p9
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344528⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 291, 7, 1173543, 1564063, 0, 0, 0⟩, ⟨1, 209, 4, 1564064, 1878814, 50223188996, 49894989493, 0⟩, ⟨2, 218, 4, 1878815, 2236911, 11915983229, 11590246714, 0⟩, ⟨3, 214, 4, 2236912, 2663479, 0, 0, 0⟩, ⟨1, 208, 2, 2663480, 4434613, 229077983015, 228884019931, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (726206, 132081300, 48479418, 28390742458)
  | 1 => (245232, 32299696, 10925024, 5069190464)
  | 2 => (245232, 32299696, 10925024, 5069190464)
  | 3 => (245232, 32299696, 10925024, 5069190464)
  | _ => (726206, 132081300, 48479418, 28390742458)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 9) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_314_103_51.symm
  | 1, _ => groupStats_230_69_31.symm
  | 2, _ => groupStats_230_69_31.symm
  | 3, _ => groupStats_230_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 9 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 9 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p9

namespace p10
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344510⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 276, 6, 1304614, 1650428, 60389618688, 58801545243, 0⟩, ⟨1, 212, 4, 1650429, 1965840, 28911194780, 28587935545, 0⟩, ⟨2, 221, 4, 1965841, 2298805, 16111166041, 15778085423, 0⟩, ⟨3, 216, 4, 2298806, 2729715, 0, 0, 0⟩, ⟨2, 208, 2, 2729716, 4434613, 211490788735, 211301278403, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_44, tailRank_94_44)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_94_44, tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_94_44.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571455, 97276635, 34766235, 19621311345)
  | 1 => (243984, 32012656, 10868080, 5003171264)
  | 2 => (243984, 32012656, 10868080, 5003171264)
  | 3 => (243984, 32012656, 10868080, 5003171264)
  | _ => (571455, 97276635, 34766235, 19621311345)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 10) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_295_94_44.symm
  | 1, _ => groupStats_229_69_31.symm
  | 2, _ => groupStats_229_69_31.symm
  | 3, _ => groupStats_229_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 10 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 10 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p10

namespace p11
private def book : Nat → BankSpec
  | 0 => ⟨284, 88, 43, 2000000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344496⟩
  | 3 => ⟨239, 75, 34, 3200000, 1572⟩
  | _ => ⟨284, 88, 43, 2000000, 1572⟩
private def bonds : List AQInterval := [⟨0, 255, 5, 1435685, 1825964, 39626291355, 38940093132, 0⟩, ⟨1, 217, 4, 1825965, 2150277, 10287188996, 9963944053, 0⟩, ⟨1, 221, 4, 2150278, 2501034, 0, 0, 0⟩, ⟨2, 221, 4, 2501035, 2979856, 0, 0, 0⟩, ⟨3, 211, 2, 2979857, 4434613, 202303585870, 202114077920, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_88_43, tailRank_88_43)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_88_43, tailRank_88_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_88_43.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (487784, 79655026, 27846962, 15450598174)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (487784, 79655026, 27846962, 15450598174)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_284_88_43.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_82_40, tailRank_82_40)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_82_40, tailRank_82_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_82_40.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (410779, 64233142, 21864357, 11962663726)
  | 1 => (242736, 31726864, 10811136, 4937724896)
  | 2 => (242736, 31726864, 10811136, 4937724896)
  | 3 => (242736, 31726864, 10811136, 4937724896)
  | _ => (410779, 64233142, 21864357, 11962663726)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 11) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_273_82_40.symm
  | 1, _ => groupStats_228_69_31.symm
  | 2, _ => groupStats_228_69_31.symm
  | 3, _ => groupStats_228_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 11 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 11 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p11

namespace p12
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344527⟩
  | 3 => ⟨239, 75, 34, 3200000, 344482⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 212, 4, 1566756, 1998797, 53275971750, 52940546847, 0⟩, ⟨1, 222, 4, 1998798, 2325459, 0, 0, 0⟩, ⟨2, 216, 4, 2325460, 2704797, 0, 0, 0⟩, ⟨3, 226, 4, 2704798, 3191567, 0, 0, 0⟩, ⟨0, 212, 2, 3191568, 4434613, 187529188735, 187342651139, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (241488, 31442320, 10754192, 4872848864)
  | 1 => (241488, 31442320, 10754192, 4872848864)
  | 2 => (241488, 31442320, 10754192, 4872848864)
  | 3 => (241488, 31442320, 10754192, 4872848864)
  | _ => (241488, 31442320, 10754192, 4872848864)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 12) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_227_69_31.symm
  | 1, _ => groupStats_227_69_31.symm
  | 2, _ => groupStats_227_69_31.symm
  | 3, _ => groupStats_227_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 12 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 12 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p12

namespace p13
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344514⟩
  | 3 => ⟨239, 75, 34, 3200000, 68280⟩
  | _ => ⟨239, 75, 34, 3200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 214, 4, 1697827, 2119159, 30879183229, 30551094092, 0⟩, ⟨1, 220, 4, 2119160, 2439027, 0, 0, 0⟩, ⟨2, 219, 4, 2439028, 2842645, 0, 0, 0⟩, ⟨3, 232, 4, 2842646, 3347569, 0, 0, 0⟩, ⟨1, 209, 2, 3347570, 4434613, 161922803193, 161745182217, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (240240, 31159024, 10697248, 4808540672)
  | 1 => (240240, 31159024, 10697248, 4808540672)
  | 2 => (240240, 31159024, 10697248, 4808540672)
  | 3 => (240240, 31159024, 10697248, 4808540672)
  | _ => (240240, 31159024, 10697248, 4808540672)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 13) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_226_69_31.symm
  | 1, _ => groupStats_226_69_31.symm
  | 2, _ => groupStats_226_69_31.symm
  | 3, _ => groupStats_226_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 13 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 13 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p13

namespace p14
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 229777⟩
  | 2 => ⟨239, 75, 34, 3200000, 102327⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 222, 4, 1828898, 2239598, 13630809300, 13156410180, 0⟩, ⟨0, 224, 4, 2239599, 2567745, 0, 0, 0⟩, ⟨1, 222, 4, 2567746, 2992033, 0, 0, 0⟩, ⟨2, 228, 4, 2992034, 3537516, 0, 0, 0⟩, ⟨0, 210, 2, 3537517, 4434613, 147282806106, 147108157866, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (238992, 30876976, 10640304, 4744797824)
  | 1 => (238992, 30876976, 10640304, 4744797824)
  | 2 => (238992, 30876976, 10640304, 4744797824)
  | _ => (238992, 30876976, 10640304, 4744797824)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 14) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_225_69_31.symm
  | 1, _ => groupStats_225_69_31.symm
  | 2, _ => groupStats_225_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 14 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 14 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p14

namespace p15
private def book : Nat → BankSpec
  | 0 => ⟨300, 93, 43, 3200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 342739⟩
  | 2 => ⟨239, 75, 34, 3200000, 1572⟩
  | 3 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨300, 93, 43, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 283, 5, 1959969, 2379624, 25437144510, 24300358830, 0⟩, ⟨1, 294, 5, 2379625, 2717401, 95765744274, 94702368658, 0⟩, ⟨2, 214, 3, 2717402, 3147810, 43426624515, 43192769283, 0⟩, ⟨3, 226, 3, 3147811, 3723913, 23279398255, 23037617315, 0⟩, ⟨3, 211, 2, 3723914, 4434613, 132662009025, 132490333521, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_93_43, tailRank_93_43)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_93_43, tailRank_93_43)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_93_43.symm
  | 1, _ => rank_eq_109_54.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (571098, 98518706, 34375264, 20185283404)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (571098, 98518706, 34375264, 20185283404)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_300_93_43.symm
  | 1, _ => groupStats_323_109_54.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_87_40, tailRank_87_40)
  | 1 => (baseRank_103_51, tailRank_103_51)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_87_40, tailRank_87_40)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_87_40.symm
  | 1, _ => rank_eq_103_51.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (477240, 78060064, 26867628, 15185607224)
  | 1 => (709670, 126930336, 47346702, 26786168942)
  | 2 => (237744, 30596176, 10583360, 4681617824)
  | 3 => (237744, 30596176, 10583360, 4681617824)
  | _ => (477240, 78060064, 26867628, 15185607224)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 15) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_285_87_40.symm
  | 1, _ => groupStats_308_103_51.symm
  | 2, _ => groupStats_224_69_31.symm
  | 3, _ => groupStats_224_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 15 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 15 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p15

namespace p16
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 288, 5, 2091040, 2479101, 90716682240, 89388276570, 0⟩, ⟨1, 207, 3, 2479102, 2805373, 68711990162, 68348934545, 0⟩, ⟨1, 216, 3, 2805374, 3223348, 47263415731, 47025597248, 0⟩, ⟨2, 228, 3, 3223349, 3804891, 5276202610, 5038384127, 0⟩, ⟨2, 218, 2, 3804892, 4434613, 134085994494, 133908373518, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_44, tailRank_94_44)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_94_44, tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_94_44.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (557685, 93248910, 33907185, 18443161620)
  | 1 => (236496, 30316624, 10526416, 4618998176)
  | 2 => (236496, 30316624, 10526416, 4618998176)
  | _ => (557685, 93248910, 33907185, 18443161620)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 16) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_289_94_44.symm
  | 1, _ => groupStats_223_69_31.symm
  | 2, _ => groupStats_223_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 16 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 16 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p16

namespace p17
private def book : Nat → BankSpec
  | 0 => ⟨305, 100, 47, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 345421⟩
  | 4 => ⟨239, 75, 34, 3200000, 345646⟩
  | _ => ⟨305, 100, 47, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 294, 5, 2222111, 2658460, 46652682240, 45329743260, 0⟩, ⟨1, 212, 3, 2658461, 3030609, 61298620120, 61060802828, 0⟩, ⟨2, 228, 3, 3030610, 3524252, 49221776665, 48968206016, 0⟩, ⟨3, 173, 2, 3524253, 4119926, 51878114820, 51758462196, 0⟩, ⟨4, 149, 1, 4119927, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_100_47, tailRank_100_47)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_100_47, tailRank_100_47)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_100_47.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (663552, 117216936, 42927440, 24474067704)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (663552, 117216936, 42927440, 24474067704)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_305_100_47.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_94_44, tailRank_94_44)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | 4 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_94_44, tailRank_94_44)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_94_44.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | 4, _ => rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (555390, 92585655, 33764010, 18251480925)
  | 1 => (235248, 30038320, 10469472, 4556936384)
  | 2 => (235248, 30038320, 10469472, 4556936384)
  | 3 => (235248, 30038320, 10469472, 4556936384)
  | 4 => (235248, 30038320, 10469472, 4556936384)
  | _ => (555390, 92585655, 33764010, 18251480925)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 17) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_288_94_44.symm
  | 1, _ => groupStats_222_69_31.symm
  | 2, _ => groupStats_222_69_31.symm
  | 3, _ => groupStats_222_69_31.symm
  | 4, _ => groupStats_222_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 17 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 17 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p17

namespace p18
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 45486⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 344527⟩
  | _ => ⟨323, 109, 54, 4200000, 45486⟩
private def bonds : List AQInterval := [⟨0, 299, 5, 2353182, 2761497, 118071868421, 116976270697, 0⟩, ⟨1, 215, 3, 2761498, 3122375, 45324220120, 45088384652, 0⟩, ⟨2, 225, 3, 3122376, 3636583, 21186602610, 20946810243, 0⟩, ⟨3, 225, 3, 3636584, 4236946, 0, 0, 0⟩, ⟨1, 221, 2, 4236947, 4434613, 107397997386, 107224835514, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (701402, 124392060, 46780344, 26006912698)
  | 1 => (234000, 29761264, 10412528, 4495429952)
  | 2 => (234000, 29761264, 10412528, 4495429952)
  | 3 => (234000, 29761264, 10412528, 4495429952)
  | _ => (701402, 124392060, 46780344, 26006912698)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 18) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_305_103_51.symm
  | 1, _ => groupStats_221_69_31.symm
  | 2, _ => groupStats_221_69_31.symm
  | 3, _ => groupStats_221_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 18 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 18 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p18

namespace p19
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1572⟩
  | 2 => ⟨239, 75, 34, 3200000, 1500⟩
  | 3 => ⟨239, 75, 34, 3200000, 345414⟩
  | 4 => ⟨239, 75, 34, 3200000, 344745⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 306, 5, 2484253, 2707291, 148223563604, 147083503468, 0⟩, ⟨1, 213, 3, 2707292, 3043751, 41529028915, 41297155904, 0⟩, ⟨2, 223, 3, 3043752, 3500595, 38962598255, 38718871618, 0⟩, ⟨3, 173, 2, 3500596, 4059904, 51878114820, 51758462196, 0⟩, ⟨4, 202, 2, 4059905, 4434613, 75110047200, 74960667216, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | 4 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 5 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | 4, _ => rank_eq_75_34.symm
  | k + 5, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | 4 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 5 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | 4, _ => groupStats_239_75_34.symm
  | k + 5, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | 4 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 5) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | 4, _ => rank_eq_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (698646, 123551480, 46591558, 25750535798)
  | 1 => (232752, 29485456, 10355584, 4434476384)
  | 2 => (232752, 29485456, 10355584, 4434476384)
  | 3 => (232752, 29485456, 10355584, 4434476384)
  | 4 => (232752, 29485456, 10355584, 4434476384)
  | _ => (698646, 123551480, 46591558, 25750535798)
private theorem hpS : ∀ i, decide (i < 5) = true → pS i = let b := book i; statsWU (b.D - 19) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_304_103_51.symm
  | 1, _ => groupStats_220_69_31.symm
  | 2, _ => groupStats_220_69_31.symm
  | 3, _ => groupStats_220_69_31.symm
  | 4, _ => groupStats_220_69_31.symm
  | k + 5, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 5 book 1481 2030 4434613 (323, 109, 54, 4200000) 19 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 5)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 19 6 3 :=
  ⟨5, book, bonds, by decide +kernel, tested⟩
end p19

namespace p20
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344810⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 313, 5, 2615324, 2929368, 87508334021, 86362268466, 0⟩, ⟨1, 219, 3, 2929369, 3289681, 31225015731, 30989187012, 0⟩, ⟨1, 229, 3, 3289682, 3812023, 7119398255, 6879622165, 0⟩, ⟨2, 197, 2, 3812024, 4434613, 79372456020, 79226048772, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (695890, 122713656, 46402772, 25495837302)
  | 1 => (231504, 29210896, 10298640, 4374073184)
  | 2 => (231504, 29210896, 10298640, 4374073184)
  | _ => (695890, 122713656, 46402772, 25495837302)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 20) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_303_103_51.symm
  | 1, _ => groupStats_219_69_31.symm
  | 2, _ => groupStats_219_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 20 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 20 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p20

namespace p21
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 345414⟩
  | 3 => ⟨239, 75, 34, 3200000, 344760⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 318, 5, 2746395, 3127694, 18057134021, 16917633258, 0⟩, ⟨1, 225, 3, 3127695, 3592192, 20949802610, 20710039621, 0⟩, ⟨2, 174, 2, 3592193, 4105110, 37324517760, 37207837872, 0⟩, ⟨3, 202, 2, 4105111, 4434613, 75110047200, 74960667216, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (693134, 121878588, 46213986, 25242811698)
  | 1 => (230256, 28937584, 10241696, 4314217856)
  | 2 => (230256, 28937584, 10241696, 4314217856)
  | 3 => (230256, 28937584, 10241696, 4314217856)
  | _ => (693134, 121878588, 46213986, 25242811698)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 21) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_302_103_51.symm
  | 1, _ => groupStats_218_69_31.symm
  | 2, _ => groupStats_218_69_31.symm
  | 3, _ => groupStats_218_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 21 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 21 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p21

namespace p22
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1572⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | 2 => ⟨239, 75, 34, 3200000, 344554⟩
  | 3 => ⟨239, 75, 34, 3200000, 344733⟩
  | _ => ⟨323, 109, 54, 4200000, 1572⟩
private def bonds : List AQInterval := [⟨0, 321, 5, 2877466, 3258047, 0, 0, 0⟩, ⟨1, 228, 3, 3258048, 3752668, 4975402610, 4737621445, 0⟩, ⟨2, 226, 3, 3752669, 4292413, 0, 0, 0⟩, ⟨3, 205, 2, 4292414, 4434613, 65702044260, 65552664276, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | 3 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 4 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | 3, _ => rank_eq_75_34.symm
  | k + 4, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | 3 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 4 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | 3, _ => groupStats_239_75_34.symm
  | k + 4, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | 3 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 4) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | 3, _ => rank_eq_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (690378, 121046276, 46025200, 24991453474)
  | 1 => (229008, 28665520, 10184752, 4254907904)
  | 2 => (229008, 28665520, 10184752, 4254907904)
  | 3 => (229008, 28665520, 10184752, 4254907904)
  | _ => (690378, 121046276, 46025200, 24991453474)
private theorem hpS : ∀ i, decide (i < 4) = true → pS i = let b := book i; statsWU (b.D - 22) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_301_103_51.symm
  | 1, _ => groupStats_217_69_31.symm
  | 2, _ => groupStats_217_69_31.symm
  | 3, _ => groupStats_217_69_31.symm
  | k + 4, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 4 book 1481 2030 4434613 (323, 109, 54, 4200000) 22 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 4)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 22 6 3 :=
  ⟨4, book, bonds, by decide +kernel, tested⟩
end p22

namespace p23
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344798⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 223, 3, 3008537, 3445866, 38178598255, 37934968883, 0⟩, ⟨0, 234, 3, 3445867, 3954696, 0, 0, 0⟩, ⟨1, 199, 2, 3954697, 4434613, 67391656020, 67246735140, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (227760, 28394704, 10127808, 4196140832)
  | 1 => (227760, 28394704, 10127808, 4196140832)
  | _ => (227760, 28394704, 10127808, 4196140832)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 23) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_216_69_31.symm
  | 1, _ => groupStats_216_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 23 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 23 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p23

namespace p24
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344763⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 228, 3, 3139608, 3678618, 25720989579, 25475461356, 0⟩, ⟨0, 236, 3, 3678619, 4116736, 0, 0, 0⟩, ⟨1, 202, 2, 4116737, 4434613, 75110047200, 74960667216, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (226512, 28125136, 10070864, 4137914144)
  | 1 => (226512, 28125136, 10070864, 4137914144)
  | _ => (226512, 28125136, 10070864, 4137914144)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 24) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_215_69_31.symm
  | 1, _ => groupStats_215_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 24 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 24 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p24

namespace p25
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 344853⟩
  | 2 => ⟨239, 75, 34, 3200000, 344750⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 232, 3, 3270679, 3852155, 11480985260, 11235509044, 0⟩, ⟨1, 196, 2, 3852156, 4345587, 76799658960, 76654738080, 0⟩, ⟨2, 205, 2, 4345588, 4434613, 48575650140, 48430729260, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | 2 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 3 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | 2, _ => rank_eq_75_34.symm
  | k + 3, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | 2 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 3 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | 2, _ => groupStats_239_75_34.symm
  | k + 3, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | 2 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 3) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | 2, _ => rank_eq_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (225264, 27856816, 10013920, 4080225344)
  | 1 => (225264, 27856816, 10013920, 4080225344)
  | 2 => (225264, 27856816, 10013920, 4080225344)
  | _ => (225264, 27856816, 10013920, 4080225344)
private theorem hpS : ∀ i, decide (i < 3) = true → pS i = let b := book i; statsWU (b.D - 25) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_214_69_31.symm
  | 1, _ => groupStats_214_69_31.symm
  | 2, _ => groupStats_214_69_31.symm
  | k + 3, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 3 book 1481 2030 4434613 (323, 109, 54, 4200000) 25 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 3)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 25 6 3 :=
  ⟨3, book, bonds, by decide +kernel, tested⟩
end p25

namespace p26
private def book : Nat → BankSpec
  | 0 => ⟨239, 75, 34, 3200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 153286⟩
  | _ => ⟨239, 75, 34, 3200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 234, 3, 3401750, 4007902, 8049123884, 7693594254, 0⟩, ⟨1, 232, 3, 4007903, 4434613, 0, 0, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_75_34, tailRank_75_34)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_75_34, tailRank_75_34)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_75_34.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (297675, 40970615, 14411530, 6693128785)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (297675, 40970615, 14411530, 6693128785)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_239_75_34.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_69_31, tailRank_69_31)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_69_31, tailRank_69_31)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_69_31.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (224016, 27589744, 9956976, 4023071936)
  | 1 => (224016, 27589744, 9956976, 4023071936)
  | _ => (224016, 27589744, 9956976, 4023071936)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 26) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_213_69_31.symm
  | 1, _ => groupStats_213_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 26 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 26 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p26

namespace p27
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3532821, 4117467, 7178588037, 5859773895, 0⟩, ⟨1, 215, 2, 4117468, 4434613, 108588409025, 108419720152, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (676598, 116926056, 45081270, 23759480134)
  | 1 => (222768, 27323920, 9900032, 3966451424)
  | _ => (676598, 116926056, 45081270, 23759480134)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 27) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_296_103_51.symm
  | 1, _ => groupStats_212_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 27 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 27 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p27

namespace p28
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨239, 75, 34, 3200000, 1500⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 314, 4, 3663892, 4115118, 28897392759, 27576525674, 0⟩, ⟨1, 212, 2, 4115119, 4434613, 100834817809, 100670578115, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_75_34, tailRank_75_34)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_75_34.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (297675, 40970615, 14411530, 6693128785)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_239_75_34.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_69_31, tailRank_69_31)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (673842, 116110280, 44892484, 23518010438)
  | 1 => (221520, 27059344, 9843088, 3910361312)
  | _ => (673842, 116110280, 44892484, 23518010438)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 28) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_295_103_51.symm
  | 1, _ => groupStats_211_69_31.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 28 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 28 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p28

namespace p29
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨323, 109, 54, 4200000, 20510⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 312, 4, 3794963, 4051199, 0, 0, 0⟩, ⟨1, 269, 3, 4051200, 4434613, 202321037100, 201760841516, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_109_54, tailRank_109_54)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_109_54.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (830060, 155883420, 58598540, 34510707000)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_323_109_54.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_103_51, tailRank_103_51)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_103_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (671086, 115297260, 44703698, 23278169538)
  | 1 => (671086, 115297260, 44703698, 23278169538)
  | _ => (671086, 115297260, 44703698, 23278169538)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 29) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_294_103_51.symm
  | 1, _ => groupStats_294_103_51.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 29 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 29 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p29

namespace p30
private def book : Nat → BankSpec
  | 0 => ⟨323, 109, 54, 4200000, 1500⟩
  | 1 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨323, 109, 54, 4200000, 1500⟩
private def bonds : List AQInterval := [⟨0, 313, 4, 3926034, 3996637, 0, 0, 0⟩, ⟨1, 198, 2, 3996638, 4434613, 49929290778, 49800335253, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_109_54, tailRank_109_54)
  | 1 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_109_54, tailRank_109_54)
private theorem hyT : ∀ i, i < 2 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_109_54.symm
  | 1, _ => rank_eq_71_31.symm
  | k + 2, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (830060, 155883420, 58598540, 34510707000)
  | 1 => (230256, 28116160, 10490000, 4050029200)
  | _ => (830060, 155883420, 58598540, 34510707000)
private theorem hyS : ∀ i, i < 2 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_323_109_54.symm
  | 1, _ => groupStats_210_71_31.symm
  | k + 2, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_103_51, tailRank_103_51)
  | 1 => (baseRank_65_28, tailRank_65_28)
  | _ => (baseRank_103_51, tailRank_103_51)
private theorem hpT : ∀ i, decide (i < 2) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_103_51.symm
  | 1, _ => rank_eq_65_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (668330, 114486996, 44514912, 23039951922)
  | 1 => (163647, 17282666, 6797020, 2141430644)
  | _ => (668330, 114486996, 44514912, 23039951922)
private theorem hpS : ∀ i, decide (i < 2) = true → pS i = let b := book i; statsWU (b.D - 30) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_293_103_51.symm
  | 1, _ => groupStats_180_65_28.symm
  | k + 2, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 2 book 1481 2030 4434613 (323, 109, 54, 4200000) 30 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 2)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 30 6 3 :=
  ⟨2, book, bonds, by decide +kernel, tested⟩
end p30

namespace p31
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 199, 2, 4057105, 4434613, 51346888239, 51216748860, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_28, tailRank_65_28)
  | _ => (baseRank_65_28, tailRank_65_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_65_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (162545, 17084306, 6749837, 2105725844)
  | _ => (162545, 17084306, 6749837, 2105725844)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 31) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_179_65_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 31 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 31 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p31

namespace p32
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 203, 2, 4188176, 4434613, 44505283195, 44373990134, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_28, tailRank_65_28)
  | _ => (baseRank_65_28, tailRank_65_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_65_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (161443, 16887048, 6702654, 2070416662)
  | _ => (161443, 16887048, 6702654, 2070416662)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 32) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_178_65_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 32 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 32 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p32

namespace p33
private def book : Nat → BankSpec
  | 0 => ⟨210, 71, 31, 3200000, 881⟩
  | _ => ⟨210, 71, 31, 3200000, 881⟩
private def bonds : List AQInterval := [⟨0, 205, 2, 4319247, 4434613, 33926083195, 33796102616, 0⟩]
private def yT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_71_31, tailRank_71_31)
  | _ => (baseRank_71_31, tailRank_71_31)
private theorem hyT : ∀ i, i < 1 → yT i = let b := book i; buildWUTables b.w b.u
  | 0, _ => rank_eq_71_31.symm
  | k + 1, hk => by omega
private def yS : Nat → Nat × Nat × Nat × Nat
  | 0 => (230256, 28116160, 10490000, 4050029200)
  | _ => (230256, 28116160, 10490000, 4050029200)
private theorem hyS : ∀ i, i < 1 → yS i = let b := book i; statsWU b.D b.w b.u
  | 0, _ => groupStats_210_71_31.symm
  | k + 1, hk => by omega
private def pT : Nat → BTree Nat × BTree Nat
  | 0 => (baseRank_65_28, tailRank_65_28)
  | _ => (baseRank_65_28, tailRank_65_28)
private theorem hpT : ∀ i, decide (i < 1) = true → pT i = let b := book i; buildWUTables (b.w - 6) (b.u - 3)
  | 0, _ => rank_eq_65_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private def pS : Nat → Nat × Nat × Nat × Nat
  | 0 => (160341, 16690892, 6655471, 2035500894)
  | _ => (160341, 16690892, 6655471, 2035500894)
private theorem hpS : ∀ i, decide (i < 1) = true → pS i = let b := book i; statsWU (b.D - 33) (b.w - 6) (b.u - 3)
  | 0, _ => groupStats_177_65_28.symm
  | k + 1, hk => by have := of_decide_eq_true hk; omega
private theorem tested : Rated.checkProfileCanon 1 book 1481 2030 4434613 (323, 109, 54, 4200000) 33 6 3 bonds = true :=
  Rated.checkProfileCanon_of_cache (yTbl := yT) (pTbl := pT) (ySt := yS) (pSt := pS)
    (mask := fun i => decide (i < 1)) hyT hyS (by decide +kernel) hpT hpS (by decide +kernel)
theorem offer : HasBook 33 6 3 :=
  ⟨1, book, bonds, by decide +kernel, tested⟩
end p33

theorem choose (d : Nat) (hd : 6 - 3 ≤ d) (hdHi : d ≤ 33)
    (hLive : lamStartExact d 6 1481 2030 ≤ 4434613) : HasBook d 6 3 := by
  match d with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => exact p3.offer
  | 4 => exact p4.offer
  | 5 => exact p5.offer
  | 6 => exact p6.offer
  | 7 => exact p7.offer
  | 8 => exact p8.offer
  | 9 => exact p9.offer
  | 10 => exact p10.offer
  | 11 => exact p11.offer
  | 12 => exact p12.offer
  | 13 => exact p13.offer
  | 14 => exact p14.offer
  | 15 => exact p15.offer
  | 16 => exact p16.offer
  | 17 => exact p17.offer
  | 18 => exact p18.offer
  | 19 => exact p19.offer
  | 20 => exact p20.offer
  | 21 => exact p21.offer
  | 22 => exact p22.offer
  | 23 => exact p23.offer
  | 24 => exact p24.offer
  | 25 => exact p25.offer
  | 26 => exact p26.offer
  | 27 => exact p27.offer
  | 28 => exact p28.offer
  | 29 => exact p29.offer
  | 30 => exact p30.offer
  | 31 => exact p31.offer
  | 32 => exact p32.offer
  | 33 => exact p33.offer
  | _ + 34 => omega

end R6H3

end Koala7000.Anchor25QCert.UpperLow7040

end BundlePiece5
